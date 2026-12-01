import PuddingDB.Groups
import Std.Data.HashSet

/-! What a positive Datalog program means, and a solver whose result type proves that its answer is exact.

The search in `saturate` only suggests derivations. `Table.derive` checks each one before adding its fact,
and `closedFrom` checks that nothing is missing. Neither guarantee depends on the search being right. -/

namespace PuddingDB.Fixpoint

inductive Term where
  | var (name : Nat)
  | const (value : Nat)
  deriving DecidableEq, Inhabited

structure Atom where
  rel : Nat
  args : List Term
  deriving DecidableEq, Inhabited

structure Rule where
  head : Atom
  body : List Atom
  deriving DecidableEq, Inhabited

structure Fact where
  rel : Nat
  args : List Nat
  deriving DecidableEq, Hashable, Inhabited

def Term.eval (σ : Nat → Nat) : Term → Nat
  | .var x => σ x
  | .const c => c

def Atom.inst (σ : Nat → Nat) (a : Atom) : Fact := ⟨a.rel, a.args.map (Term.eval σ)⟩

/-- Whether some arguments agree with the ones that are known. -/
def fits : List (Option Nat) → List Nat → Bool
  | [], [] => true
  | p :: ps, v :: vs => p.all (· == v) && fits ps vs
  | _, _ => false

/-- The database, as the solver sees it. The solver asks for stored facts when it needs them, and never
keeps a copy. A lookup must include every stored fact that fits, and each one is checked with `holds`. -/
structure Source where
  holds : Fact → Bool
  lookup : Nat → List (Option Nat) → List Fact
  complete : ∀ f known, holds f = true → fits known f.args = true → f ∈ lookup f.rel known

/-- The meaning of a program: the stored facts, and everything its rules derive from them. -/
inductive Derivable (rules : List Rule) (source : Source) : Fact → Prop where
  | stored {f} (h : source.holds f = true) : Derivable rules source f
  | rule {r} (h : r ∈ rules) (σ : Nat → Nat)
      (premises : ∀ a ∈ r.body, Derivable rules source (a.inst σ)) :
      Derivable rules source (r.head.inst σ)

/-! ### Matching one atom -/

abbrev Env := List (Nat × Nat)

def Env.Agrees (env : Env) (σ : Nat → Nat) : Prop := ∀ x v, env.lookup x = some v → σ x = v

def Term.value? (env : Env) : Term → Option Nat
  | .var x => env.lookup x
  | .const c => some c

def unify : List Term → List Nat → Env → Option Env
  | [], [], env => some env
  | .const c :: ts, v :: vs, env => if c = v then unify ts vs env else none
  | .var x :: ts, v :: vs, env =>
    match env.lookup x with
    | some w => if w = v then unify ts vs env else none
    | none => unify ts vs ((x, v) :: env)
  | _, _, _ => none

theorem Term.value?_eval {env : Env} {σ : Nat → Nat} (agrees : env.Agrees σ) {t : Term} {v : Nat}
    (h : t.value? env = some v) : t.eval σ = v := by
  cases t with
  | var x => exact agrees x v h
  | const c => simpa [Term.value?, Term.eval] using h

def Atom.known (a : Atom) (env : Env) : List (Option Nat) := a.args.map (Term.value? env)

theorem fits_known {env : Env} {σ : Nat → Nat} (agrees : env.Agrees σ) (ts : List Term) :
    fits (ts.map (Term.value? env)) (ts.map (Term.eval σ)) = true := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases h : t.value? env with
    | none => simp [fits, h, ih]
    | some v => simp [fits, h, ih, Term.value?_eval agrees h]

/-- Matching never misses an assignment that fits. -/
theorem unify_complete {σ : Nat → Nat} (ts : List Term) (env : Env) (agrees : env.Agrees σ) :
    ∃ env', unify ts (ts.map (Term.eval σ)) env = some env' ∧ env'.Agrees σ := by
  induction ts generalizing env with
  | nil => exact ⟨env, rfl, agrees⟩
  | cons t ts ih =>
    cases t with
    | const c => simpa [unify, Term.eval] using ih env agrees
    | var x =>
      cases h : env.lookup x with
      | some w =>
        have := agrees x w h
        simpa [unify, Term.eval, h, this] using ih env agrees
      | none =>
        have next : Env.Agrees ((x, σ x) :: env) σ := by
          intro y v hy
          rw [List.lookup_cons] at hy
          split at hy
          · rename_i eq
            have eq : y = x := by simpa using eq
            subst eq
            simpa using hy
          · exact agrees y v hy
        simpa [unify, Term.eval, h] using ih _ next

/-! ### Indexed facts -/

/-- Groups facts by relation, and optionally by the value at one argument position. -/
abbrev Key := Nat × Option (Nat × Nat)

def Fact.keys (f : Fact) : List Key :=
  (f.rel, none) :: f.args.zipIdx.map fun (v, i) => (f.rel, some (i, v))

def Atom.keys (a : Atom) (env : Env) : List Key :=
  a.args.zipIdx.filterMap fun (t, i) => (t.value? env).map fun v => (a.rel, some (i, v))

theorem Atom.keys_subset {a : Atom} {env : Env} {σ : Nat → Nat} (agrees : env.Agrees σ)
    {k : Key} (h : k ∈ a.keys env) : k ∈ (a.inst σ).keys := by
  simp only [Atom.keys, List.mem_filterMap, Option.map_eq_some_iff] at h
  obtain ⟨⟨t, i⟩, ht, v, hv, rfl⟩ := h
  have he := Term.value?_eval agrees hv
  have hi := List.mk_mem_zipIdx_iff_getElem?.mp ht
  refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(v, i), ?_, rfl⟩)
  apply List.mk_mem_zipIdx_iff_getElem?.mpr
  simp [Atom.inst, hi, he]

/-- Derived facts only, each proved derivable, with an index proved to contain all of them. -/
structure Table (rules : List Rule) (source : Source) where
  private mk ::
  facts : Std.HashSet Fact
  index : Groups Key Fact
  sound : ∀ f, f ∈ facts → Derivable rules source f
  indexed : ∀ f, f ∈ facts → ∀ k ∈ f.keys, f ∈ (Groups.group index k).2

def Table.empty (rules : List Rule) (source : Source) : Table rules source := ⟨∅, ∅, by simp, by simp⟩

/-- Whether a fact is stored or has been derived. -/
def Table.has (t : Table rules source) (f : Fact) : Bool := source.holds f || t.facts.contains f

theorem Table.has_iff {t : Table rules source} {f : Fact} :
    t.has f = true ↔ source.holds f = true ∨ f ∈ t.facts := by
  simp [Table.has]

theorem Table.derivable {t : Table rules source} {f : Fact} (h : t.has f = true) :
    Derivable rules source f := by
  rcases Table.has_iff.mp h with h | h
  · exact .stored h
  · exact t.sound f h

/-- The only way to add a fact is to supply a proof that it is derivable. -/
def Table.add (t : Table rules source) (f : Fact) (h : Derivable rules source f) : Table rules source where
  facts := t.facts.insert f
  index := Groups.add f f.keys t.index
  sound := by
    intro g hg
    rcases Std.HashSet.mem_insert.mp hg with eq | hg
    · have eq : f = g := by simpa using eq
      exact eq ▸ h
    · exact t.sound g hg
  indexed := by
    intro g hg k hk
    obtain ⟨keep, added⟩ := Groups.add_spec f f.keys t.index
    rcases Std.HashSet.mem_insert.mp hg with eq | hg
    · have eq : f = g := by simpa using eq
      subst eq
      exact added k hk
    · exact keep k g (t.indexed g hg k hk)

/-- Ask the database for stored facts, and look up derived facts here. -/
def Table.candidates (t : Table rules source) (a : Atom) (env : Env) : List Fact :=
  source.lookup a.rel (a.known env) ++
    (Groups.smallest t.index (a.keys env) (Groups.group t.index (a.rel, none))).2

theorem Table.mem_candidates {t : Table rules source} {a : Atom} {env : Env} {σ : Nat → Nat}
    (agrees : env.Agrees σ) (h : t.has (a.inst σ) = true) : a.inst σ ∈ t.candidates a env := by
  rcases Table.has_iff.mp h with h | h
  · exact List.mem_append_left _ (source.complete _ (a.known env) h (fits_known agrees a.args))
  · exact List.mem_append_right _ <|
      Groups.mem_smallest _ _ (t.indexed _ h _ (by simp [Fact.keys, Atom.inst]))
        fun _ hk => t.indexed _ h _ (Atom.keys_subset agrees hk)

/-- Check a suggested rule application. Add its conclusion only if every premise is already proved.
This always returns the table, so callers need not keep the old one, and it can be updated in place. -/
def Table.derive (t : Table rules source) (r : Rule) (hr : r ∈ rules) (env : Env) :
    Option Fact × Table rules source :=
  let σ := fun x => (env.lookup x).getD 0
  if h : ∀ a ∈ r.body, t.has (a.inst σ) = true then
    let f := r.head.inst σ
    if t.has f then (none, t)
    else (some f, t.add f (.rule hr σ fun a ha => t.derivable (h a ha)))
  else (none, t)

/-! ### Checking that nothing is missing -/

/-- Charge one step against an optional limit. -/
def step (limit : Option Nat) (work : Nat) : Except String Nat :=
  match limit with
  | some n => if n ≤ work then .error "Datalog work limit exceeded" else .ok (work + 1)
  | none => .ok (work + 1)

def checkAll (check : α → Nat → Except String Nat) : List α → Nat → Except String Nat
  | [], work => .ok work
  | x :: xs, work =>
    match check x work with
    | .error e => .error e
    | .ok work => checkAll check xs work

theorem checkAll_spec {check : α → Nat → Except String Nat} (xs : List α) {work result : Nat}
    (h : checkAll check xs work = .ok result) : ∀ x ∈ xs, ∃ a b, check x a = .ok b := by
  induction xs generalizing work with
  | nil => simp
  | cons x xs ih =>
    simp only [checkAll] at h
    split at h
    · contradiction
    · rename_i next hx
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨_, _, hx⟩
      · exact ih h y hy

def Atom.inst? (env : Env) (a : Atom) : Option Fact :=
  (a.args.mapM (Term.value? env)).map (⟨a.rel, ·⟩)

theorem mapM_value? {env : Env} {σ : Nat → Nat} (agrees : env.Agrees σ) (ts : List Term) {vs : List Nat}
    (h : ts.mapM (Term.value? env) = some vs) : ts.map (Term.eval σ) = vs := by
  induction ts generalizing vs with
  | nil => simpa using h
  | cons t ts ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨v, hv, rest, hrest, rfl⟩ := h
    simp [Term.value?_eval agrees hv, ih hrest]

/-- Check that the conclusion is present for every way to match the rest of a rule's body. -/
def closedFrom (t : Table rules source) (limit : Option Nat) (head : Atom) :
    List Atom → Env → Nat → Except String Nat
  | [], env, work =>
    match head.inst? env with
    | none => .error "a rule's conclusion has an unbound variable"
    | some f => if t.has f then step limit work else .error "Datalog search missed a fact"
  | a :: rest, env, work =>
    checkAll (fun f work =>
      match step limit work with
      | .error e => .error e
      | .ok work =>
        match unify a.args f.args env with
        | none => .ok work
        | some env => closedFrom t limit head rest env work) (t.candidates a env) work

theorem closedFrom_spec {t : Table rules source} {limit : Option Nat} {head : Atom} (body : List Atom)
    {env : Env} {work result : Nat} (h : closedFrom t limit head body env work = .ok result)
    {σ : Nat → Nat} (agrees : env.Agrees σ) (premises : ∀ a ∈ body, t.has (a.inst σ) = true) :
    t.has (head.inst σ) = true := by
  induction body generalizing env work result with
  | nil =>
    simp only [closedFrom] at h
    split at h
    · contradiction
    · rename_i f hf
      split at h
      · rename_i present
        simp only [Atom.inst?, Option.map_eq_some_iff] at hf
        obtain ⟨vs, hvs, rfl⟩ := hf
        simpa [Atom.inst, mapM_value? agrees _ hvs] using present
      · contradiction
  | cons a rest ih =>
    simp only [closedFrom] at h
    obtain ⟨before, after, hcheck⟩ :=
      checkAll_spec _ h _ (Table.mem_candidates agrees (premises a (by simp)))
    obtain ⟨env', hunify, agrees'⟩ := unify_complete a.args env agrees
    split at hcheck
    · contradiction
    · simp only [Atom.inst, hunify] at hcheck
      exact ih hcheck agrees' fun b hb => premises b (by simp [hb])

/-- If no rule can add anything, the stored and derived facts include everything derivable. -/
theorem complete_of_closed {t : Table rules source}
    (closed : ∀ r ∈ rules, ∀ σ, (∀ a ∈ r.body, t.has (a.inst σ) = true) → t.has (r.head.inst σ) = true)
    {f : Fact} (h : Derivable rules source f) : t.has f = true := by
  induction h with
  | stored h => exact Table.has_iff.mpr (.inl h)
  | rule h σ _ ih => exact closed _ h σ ih

/-! ### Search, which does not need to be trusted -/

/-- Collect the ways to match some atoms. -/
def matchAtoms (t : Table rules source) (limit : Option Nat) :
    List Atom → Env → Nat × List Env → Except String (Nat × List Env)
  | [], env, (work, found) => .ok (work, env :: found)
  | a :: rest, env, state =>
    (t.candidates a env).foldlM (init := state) fun (work, found) f => do
      let work ← step limit work
      match unify a.args f.args env with
      | none => return (work, found)
      | some env => matchAtoms t limit rest env (work, found)

/-- Use each derived fact in every body position, joined with the database and all the facts found so far. -/
partial def saturate (t : Table rules source) (limit : Option Nat) (work : Nat) :
    List Fact → Except String (Table rules source × Nat)
  | [] => .ok (t, work)
  | f :: queue => do
    let mut t := t
    let mut work := work
    let mut queue := queue
    for ⟨r, hr⟩ in rules.attach do
      for (a, i) in r.body.zipIdx do
        work ← step limit work
        if a.rel == f.rel then
          if let some env := unify a.args f.args [] then
            let (next, envs) ← matchAtoms t limit (r.body.eraseIdx i) env (work, [])
            work := next
            for env in envs do
              let (added, next) := t.derive r hr env
              t := next
              if let some g := added then queue := g :: queue
    saturate t limit work queue

/-- The derived part of a program's exact meaning, or an error. Together with the facts already in the
database, it contains exactly what is derivable. A limit can stop a run, but never changes its answer. -/
def solve (rules : List Rule) (source : Source) (limit : Option Nat := none) :
    Except String ({ facts : Std.HashSet Fact //
      ∀ f, source.holds f = true ∨ f ∈ facts ↔ Derivable rules source f } × Nat) := do
  let mut t := Table.empty rules source
  let mut queue := []
  let mut work := 0
  -- First apply every rule to what is already known. After that, each step must use a new fact.
  for ⟨r, hr⟩ in rules.attach do
    work ← step limit work
    let (next, envs) ← matchAtoms t limit r.body [] (work, [])
    work := next
    for env in envs do
      let (added, next) := t.derive r hr env
      t := next
      if let some f := added then queue := f :: queue
  let (table, used) ← saturate t limit work queue
  match closed : checkAll (fun (r : Rule) work => closedFrom table limit r.head r.body [] work) rules used with
  | .error e => throw e
  | .ok total =>
    return (⟨table.facts, fun f => by
      rw [← Table.has_iff]
      refine ⟨table.derivable, complete_of_closed fun r hr σ premises => ?_⟩
      obtain ⟨_, _, h⟩ := checkAll_spec _ closed r hr
      exact closedFrom_spec _ h (by intro x v hx; simp at hx) premises⟩, total)

end PuddingDB.Fixpoint

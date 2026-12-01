import Std.Data.HashSet
import Std.Data.HashMap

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

/-- The meaning of a program: the given facts, and everything its rules derive from them. -/
inductive Derivable (rules : List Rule) (start : List Fact) : Fact → Prop where
  | start {f} (h : f ∈ start) : Derivable rules start f
  | rule {r} (h : r ∈ rules) (σ : Nat → Nat)
      (premises : ∀ a ∈ r.body, Derivable rules start (a.inst σ)) :
      Derivable rules start (r.head.inst σ)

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

/-- Each group stores its size, so a search can choose the smallest. The sizes need not be trusted. -/
abbrev Index := Std.HashMap Key (Nat × List Fact)

def Index.group (index : Index) (k : Key) : Nat × List Fact := index.getD k (0, [])

def Index.addTo (f : Fact) : List Key → Index → Index
  | [], index => index
  | k :: ks, index =>
    let (n, fs) := index.group k
    Index.addTo f ks (index.insert k (n + 1, f :: fs))

theorem Index.addTo_spec (f : Fact) (ks : List Key) (index : Index) :
    (∀ k g, g ∈ (index.group k).2 → g ∈ ((Index.addTo f ks index).group k).2) ∧
    (∀ k ∈ ks, f ∈ ((Index.addTo f ks index).group k).2) := by
  induction ks generalizing index with
  | nil => exact ⟨fun _ _ h => h, by simp⟩
  | cons k ks ih =>
    simp only [Index.addTo]
    obtain ⟨keep, added⟩ := ih (index.insert k ((index.group k).1 + 1, f :: (index.group k).2))
    refine ⟨fun k' g hg => keep k' g ?_, fun k' hk' => ?_⟩
    · simp only [Index.group, Std.HashMap.getD_insert] at hg ⊢
      split
      · rename_i eq
        have eq : k = k' := by simpa using eq
        subst eq
        exact List.mem_cons_of_mem _ hg
      · exact hg
    · rcases List.mem_cons.mp hk' with rfl | hk'
      · apply keep
        simp [Index.group]
      · exact added k' hk'

def Index.smallest (index : Index) : List Key → Nat × List Fact → Nat × List Fact
  | [], best => best
  | k :: ks, best =>
    let next := index.group k
    Index.smallest index ks (if next.1 < best.1 then next else best)

theorem Index.mem_smallest {index : Index} {f : Fact} (ks : List Key) (best : Nat × List Fact)
    (hb : f ∈ best.2) (hk : ∀ k ∈ ks, f ∈ (index.group k).2) : f ∈ (index.smallest ks best).2 := by
  induction ks generalizing best with
  | nil => exact hb
  | cons k ks ih =>
    simp only [Index.smallest]
    apply ih
    · split
      · exact hk k (by simp)
      · exact hb
    · exact fun k' h => hk k' (by simp [h])

/-- Facts that are proved derivable, with an index proved to contain all of them. -/
structure Table (rules : List Rule) (start : List Fact) where
  private mk ::
  facts : Std.HashSet Fact
  index : Index
  sound : ∀ f, f ∈ facts → Derivable rules start f
  indexed : ∀ f, f ∈ facts → ∀ k ∈ f.keys, f ∈ (index.group k).2

def Table.empty (rules : List Rule) (start : List Fact) : Table rules start :=
  ⟨∅, ∅, by simp, by simp⟩

/-- The only way to add a fact is to supply a proof that it is derivable. -/
def Table.add (t : Table rules start) (f : Fact) (h : Derivable rules start f) : Table rules start where
  facts := t.facts.insert f
  index := Index.addTo f f.keys t.index
  sound := by
    intro g hg
    rcases Std.HashSet.mem_insert.mp hg with eq | hg
    · have eq : f = g := by simpa using eq
      exact eq ▸ h
    · exact t.sound g hg
  indexed := by
    intro g hg k hk
    obtain ⟨keep, added⟩ := Index.addTo_spec f f.keys t.index
    rcases Std.HashSet.mem_insert.mp hg with eq | hg
    · have eq : f = g := by simpa using eq
      subst eq
      exact added k hk
    · exact keep k g (t.indexed g hg k hk)

def Table.candidates (t : Table rules start) (a : Atom) (env : Env) : List Fact :=
  (t.index.smallest (a.keys env) (t.index.group (a.rel, none))).2

theorem Table.mem_candidates {t : Table rules start} {a : Atom} {env : Env} {σ : Nat → Nat}
    (agrees : env.Agrees σ) (h : a.inst σ ∈ t.facts) : a.inst σ ∈ t.candidates a env :=
  Index.mem_smallest _ _ (t.indexed _ h _ (by simp [Fact.keys, Atom.inst]))
    fun _ hk => t.indexed _ h _ (Atom.keys_subset agrees hk)

/-- Check a suggested rule application. Add its conclusion only if every premise is already proved.
This always returns the table, so callers need not keep the old one, and it can be updated in place. -/
def Table.derive (t : Table rules start) (r : Rule) (hr : r ∈ rules) (env : Env) :
    Option Fact × Table rules start :=
  let σ := fun x => (env.lookup x).getD 0
  if h : ∀ a ∈ r.body, a.inst σ ∈ t.facts then
    let f := r.head.inst σ
    if f ∈ t.facts then (none, t)
    else (some f, t.add f (.rule hr σ fun a ha => t.sound _ (h a ha)))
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
def closedFrom (t : Table rules start) (limit : Option Nat) (head : Atom) :
    List Atom → Env → Nat → Except String Nat
  | [], env, work =>
    match head.inst? env with
    | none => .error "a rule's conclusion has an unbound variable"
    | some f => if f ∈ t.facts then step limit work else .error "Datalog search missed a fact"
  | a :: rest, env, work =>
    checkAll (fun f work =>
      match step limit work with
      | .error e => .error e
      | .ok work =>
        match unify a.args f.args env with
        | none => .ok work
        | some env => closedFrom t limit head rest env work) (t.candidates a env) work

theorem closedFrom_spec {t : Table rules start} {limit : Option Nat} {head : Atom} (body : List Atom)
    {env : Env} {work result : Nat} (h : closedFrom t limit head body env work = .ok result)
    {σ : Nat → Nat} (agrees : env.Agrees σ) (premises : ∀ a ∈ body, a.inst σ ∈ t.facts) :
    head.inst σ ∈ t.facts := by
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

/-- A set that contains the given facts, and that no rule can extend, contains everything derivable. -/
theorem complete_of_closed {t : Table rules start} (base : ∀ f ∈ start, f ∈ t.facts)
    (closed : ∀ r ∈ rules, ∀ σ, (∀ a ∈ r.body, a.inst σ ∈ t.facts) → r.head.inst σ ∈ t.facts)
    {f : Fact} (h : Derivable rules start f) : f ∈ t.facts := by
  induction h with
  | start h => exact base _ h
  | rule h σ _ ih => exact closed _ h σ ih

/-! ### Search, which does not need to be trusted -/

/-- Collect the ways to match some atoms. -/
def matchAtoms (t : Table rules start) (limit : Option Nat) :
    List Atom → Env → Nat × List Env → Except String (Nat × List Env)
  | [], env, (work, found) => .ok (work, env :: found)
  | a :: rest, env, state =>
    (t.candidates a env).foldlM (init := state) fun (work, found) f => do
      let work ← step limit work
      match unify a.args f.args env with
      | none => return (work, found)
      | some env => matchAtoms t limit rest env (work, found)

/-- Use each new fact in every body position, joined with all the facts found so far. -/
partial def saturate (t : Table rules start) (limit : Option Nat) (work : Nat) :
    List Fact → Except String (Table rules start × Nat)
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

/-- The exact meaning of a program, or an error. The limit can stop a run, but never changes its answer. -/
def solve (rules : List Rule) (start : List Fact) (limit : Option Nat := none) :
    Except String ({ facts : Std.HashSet Fact // ∀ f, f ∈ facts ↔ Derivable rules start f } × Nat) := do
  let mut t := Table.empty rules start
  let mut queue := []
  for ⟨f, hf⟩ in start.attach do
    unless f ∈ t.facts do
      t := t.add f (.start hf)
      queue := f :: queue
  -- Rules with no premises do not depend on any fact.
  for ⟨r, hr⟩ in rules.attach do
    if r.body.isEmpty then
      let (added, next) := t.derive r hr []
      t := next
      if let some f := added then queue := f :: queue
  let (table, work) ← saturate t limit 0 queue
  if base : ∀ f ∈ start, f ∈ table.facts then
    match closed : checkAll (fun (r : Rule) work => closedFrom table limit r.head r.body [] work) rules work with
    | .error e => throw e
    | .ok total =>
      return (⟨table.facts, fun f => ⟨table.sound f, complete_of_closed base fun r hr σ premises => by
        obtain ⟨_, _, h⟩ := checkAll_spec _ closed r hr
        exact closedFrom_spec _ h (by intro x v hx; simp at hx) premises⟩⟩, total)
  else throw "Datalog search lost a given fact"

end PuddingDB.Fixpoint

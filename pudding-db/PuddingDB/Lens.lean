/-! Two-way translations. A lens reads a view out of a source, and writes a changed view back into the
source, keeping everything the view does not show. File formats are lenses from text to parsed trees,
and translations are lenses from one shape of object to another. The server composes them, so an
application reads and writes its own types without knowing where the objects are stored. -/

namespace PuddingDB

/-- A lens from sources `S` to views `V`. Not every source has a view, and not every view fits. -/
structure Lens (S V : Type) where
  /-- The view of a source, if it has one. -/
  get : S → Option V
  /-- Write a changed view back into a source that has a view. -/
  put : V → S → Option S
  /-- A new source for a view that has none yet. -/
  create : V → Option S
  /-- Writing back an unchanged view changes nothing. -/
  get_put : ∀ s v, get s = some v → put v s = some s
  /-- What is written is what is read back. -/
  put_get : ∀ s s' v, put v s = some s' → get s' = some v
  /-- A new source reads back as the view it was made for. -/
  create_get : ∀ v s, create v = some s → get s = some v

namespace Lens

/-- Read through `a`, then through `b`. Writing goes back through `b`, then `a`. -/
def comp (a : Lens S M) (b : Lens M V) : Lens S V where
  get s := (a.get s).bind b.get
  put v s := do
    let m ← a.get s
    a.put (← b.put v m) s
  create v := do a.create (← b.create v)
  get_put s v h := by
    cases hm : a.get s with
    | none => simp [hm] at h
    | some m =>
      simp only [hm, Option.bind_some] at h
      simp [b.get_put m v h, a.get_put s m hm]
  put_get s s' v h := by
    cases hm : a.get s with
    | none => simp [hm] at h
    | some m =>
      simp only [hm, Option.bind_eq_bind, Option.bind_some] at h
      cases hb : b.put v m with
      | none => simp [hb] at h
      | some m' =>
        simp only [hb, Option.bind_some] at h
        simp [a.put_get s s' m' h, b.put_get m m' v hb]
  create_get v s h := by
    cases hb : b.create v with
    | none => simp [hb] at h
    | some m =>
      simp only [hb, Option.bind_eq_bind, Option.bind_some] at h
      simp [a.create_get m s h, b.create_get v m hb]

/-- The lens that changes nothing. -/
def id : Lens S S where
  get := some
  put v _ := some v
  create := some
  get_put _ _ h := by simpa using h.symm
  put_get _ _ _ h := by simpa using h.symm
  create_get _ _ h := by simpa using h.symm

end Lens

/-- A file format: every text parses into a tree and a layout, and printing them gives the text back.
The layout holds what the tree does not, such as spacing, comments and the choice between equivalent
spellings. Printing a tree with any layout gives a text that parses back to that tree. -/
structure Format (V L : Type) where
  parse : String → V × L
  print : V → L → String
  /-- A layout for a tree that has none yet. -/
  fresh : V → L
  print_parse : ∀ s, print (parse s).1 (parse s).2 = s
  parse_print : ∀ v l, (parse (print v l)).1 = v

/-- A format is a lens from text to trees. A changed tree is printed with the old layout. -/
def Format.lens (f : Format V L) : Lens String V where
  get s := some (f.parse s).1
  put v s := some (f.print v (f.parse s).2)
  create v := some (f.print v (f.fresh v))
  get_put s v h := by
    simp only [Option.some.injEq] at h ⊢
    rw [← h, f.print_parse]
  put_get s s' v h := by
    simp only [Option.some.injEq] at h ⊢
    rw [← h, f.parse_print]
  create_get v s h := by
    simp only [Option.some.injEq] at h ⊢
    rw [← h, f.parse_print]

/-- Plain text: the whole file is the tree, and there is no layout. Any file can use it. -/
def Format.text : Format String Unit where
  parse s := (s, ())
  print s _ := s
  fresh _ := ()
  print_parse _ := rfl
  parse_print _ _ := rfl

end PuddingDB

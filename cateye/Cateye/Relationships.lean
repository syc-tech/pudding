import Cateye.Labels

namespace Cateye

/-- A product witness for ordinary Lean types and functions. The maps are part of
its type, so a proof cannot accidentally certify a different pair of projections. -/
structure IsProduct (A B P : Type) (fst : P → A) (snd : P → B) : Prop where
  universal : ∀ (T : Type) (f : T → A) (g : T → B),
    ∃ h : T → P, (∀ t, fst (h t) = f t) ∧ (∀ t, snd (h t) = g t) ∧
      ∀ k : T → P, (∀ t, fst (k t) = f t) → (∀ t, snd (k t) = g t) → k = h

/-- A coproduct witness, including existence and uniqueness for every target. -/
structure IsCoproduct (A B S : Type) (inl : A → S) (inr : B → S) : Prop where
  universal : ∀ (T : Type) (f : A → T) (g : B → T),
    ∃ h : S → T, (∀ a, h (inl a) = f a) ∧ (∀ b, h (inr b) = g b) ∧
      ∀ k : S → T, (∀ a, k (inl a) = f a) → (∀ b, k (inr b) = g b) → k = h

universe u v

/-- The two named maps are mutually inverse. -/
structure IsIsomorphism (A : Type u) (B : Type v) (forward : A → B) (backward : B → A) : Prop where
  left_inverse : ∀ a, backward (forward a) = a
  right_inverse : ∀ b, forward (backward b) = b

/-- A finite diagram of types and functions, presented by its objects and arrows.
Cone compatibility with these arrows also enforces compatibility with their composites. -/
structure FiniteDiagram (n m : Nat) where
  obj : Fin n → Type u
  source : Fin m → Fin n
  target : Fin m → Fin n
  map : (e : Fin m) → obj (source e) → obj (target e)

/-- A cone whose compatible maps uniquely factor through its apex. -/
structure IsLimit {n m : Nat} (D : FiniteDiagram.{u} n m) (L : Type u)
    (leg : (i : Fin n) → L → D.obj i) : Prop where
  commutes : ∀ (e : Fin m) (x : L), D.map e (leg (D.source e) x) = leg (D.target e) x
  universal : ∀ (T : Type u) (cone : (i : Fin n) → T → D.obj i),
    (∀ (e : Fin m) (t : T), D.map e (cone (D.source e) t) = cone (D.target e) t) →
    ∃ h : T → L, (∀ i t, leg i (h t) = cone i t) ∧
      ∀ k : T → L, (∀ i t, leg i (k t) = cone i t) → k = h

/-- A cocone whose compatible maps uniquely factor out of its apex. -/
structure IsColimit {n m : Nat} (D : FiniteDiagram.{u} n m) (L : Type u)
    (leg : (i : Fin n) → D.obj i → L) : Prop where
  commutes : ∀ (e : Fin m) (x : D.obj (D.source e)), leg (D.target e) (D.map e x) = leg (D.source e) x
  universal : ∀ (T : Type u) (cocone : (i : Fin n) → D.obj i → T),
    (∀ (e : Fin m) (x : D.obj (D.source e)), cocone (D.target e) (D.map e x) = cocone (D.source e) x) →
    ∃ h : L → T, (∀ i x, h (leg i x) = cocone i x) ∧
      ∀ k : L → T, (∀ i x, k (leg i x) = cocone i x) → k = h

/-- A lawful lens: reading after writing returns the new focus; writing back
what was read changes nothing; the last write wins. The setter is uncurried
so it is an ordinary unary morphism in the diagram. -/
structure IsLens (S : Type u) (A : Type v) (get : S → A) (put : S × A → S) : Prop where
  get_put : ∀ s a, get (put (s, a)) = a
  put_get : ∀ s, put (s, get s) = s
  put_put : ∀ s a b, put (put (s, a), b) = put (s, b)

end Cateye

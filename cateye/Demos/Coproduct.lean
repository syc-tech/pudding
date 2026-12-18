import Cateye

/-! In Set a coproduct is a tagged disjoint union, not an overlapping union.
Even equal-looking values on the two sides remain distinct. -/
namespace Demos.Coproduct

@[viz_label "A"]
inductive A where | zero | one
@[viz_label "B"]
inductive B where | red | green | blue
@[viz_label "Z"]
inductive Z where | accept | reject

@[viz_label "A + B"]
inductive Coproduct where
  | left (a : A)
  | right (b : B)

attribute [viz_label "\\mathrm{inl}(a)"] Coproduct.left
attribute [viz_label "\\mathrm{inr}(b)"] Coproduct.right

@[viz_label "\\iota_1"]
def inl (a : A) : Coproduct := .left a
@[viz_label "\\iota_2"]
def inr (b : B) : Coproduct := .right b

@[viz_label "f"]
def f : A → Z
  | .zero => .reject
  | .one => .accept
@[viz_label "g"]
def g : B → Z
  | .red => .reject
  | .green => .accept
  | .blue => .accept

@[viz_label "[f,g]"]
def copair : Coproduct → Z
  | .left a => f a
  | .right b => g b

@[viz_label "[f,g] \\circ \\iota_1 = f"]
theorem copair_inl (a : A) : copair (inl a) = f a := rfl
@[viz_label "[f,g] \\circ \\iota_2 = g"]
theorem copair_inr (b : B) : copair (inr b) = g b := rfl

@[viz_label "\\text{uniqueness of copairing}"]
theorem copair_unique (h : Coproduct → Z)
    (hl : ∀ a, h (inl a) = f a) (hr : ∀ b, h (inr b) = g b) : h = copair := by
  funext s
  cases s with
  | left a => exact hl a
  | right b => exact hr b

def desc {T : Type} (u : A → T) (v : B → T) : Coproduct → T
  | .left a => u a
  | .right b => v b

@[viz_label "[u,v] \\circ \\iota_1 = u"]
theorem desc_inl {T : Type} (u : A → T) (v : B → T) (a : A) :
    desc u v (inl a) = u a := rfl

@[viz_label "[u,v] \\circ \\iota_2 = v"]
theorem desc_inr {T : Type} (u : A → T) (v : B → T) (b : B) :
    desc u v (inr b) = v b := rfl

@[viz_label "\\text{coproduct universal property for every }T"]
theorem desc_unique {T : Type} (u : A → T) (v : B → T) (h : Coproduct → T)
    (hl : ∀ a, h (inl a) = u a) (hr : ∀ b, h (inr b) = v b) : h = desc u v := by
  funext s
  cases s with
  | left a => exact hl a
  | right b => exact hr b


/-- Proof-backed visualization of the coproduct construction. -/
theorem coproductWitness : Cateye.IsCoproduct A B Coproduct inl inr where
  universal _T u v := ⟨desc u v, desc_inl u v, desc_inr u v, fun h hl hr => desc_unique u v h hl hr⟩

/-- A coproduct is the colimit of the discrete two-object diagram. -/
def diagram : Cateye.FiniteDiagram 2 0 where
  obj := Fin.cases A (fun _ => B)
  source := Fin.elim0
  target := Fin.elim0
  map e := Fin.elim0 e

def legs : (i : Fin 2) → diagram.obj i → Coproduct :=
  Fin.cases inl (fun _ => inr)

theorem colimitWitness : Cateye.IsColimit diagram Coproduct legs where
  commutes e := Fin.elim0 e
  universal _T cocone _ := by
    refine ⟨desc (cocone 0) (cocone 1), ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · intro a; rfl
      · have hj : j = 0 := Subsingleton.elim j 0
        subst j
        intro b; rfl
    · intro k hk
      exact desc_unique (cocone 0) (cocone 1) k (hk 0) (hk 1)

end Demos.Coproduct

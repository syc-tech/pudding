import Cateye

/-! Finite objects in Set: A has two elements, B has three, and X has three.
`Product` contains every pair (six elements). The projections and pairing satisfy
both computation laws and uniqueness, the universal property of a product. -/
namespace Demos.Product

@[viz_label "A"]
inductive A where | zero | one
@[viz_label "B"]
inductive B where | red | green | blue
@[viz_label "X"]
inductive X where | first | second | third

@[viz_label "A \\times B"]
structure Product where
  left : A
  right : B

attribute [viz_label "\\pi_1"] Product.left
attribute [viz_label "\\pi_2"] Product.right

@[viz_label "f"]
def f : X → A
  | .first => .zero
  | .second => .one
  | .third => .zero

@[viz_label "g"]
def g : X → B
  | .first => .red
  | .second => .green
  | .third => .blue

@[viz_label "\\langle f,g\\rangle"]
def pair (x : X) : Product := ⟨f x, g x⟩

@[viz_label "\\pi_1 \\circ \\langle f,g\\rangle = f"]
theorem left_pair (x : X) : (pair x).left = f x := rfl

@[viz_label "\\pi_2 \\circ \\langle f,g\\rangle = g"]
theorem right_pair (x : X) : (pair x).right = g x := rfl

@[viz_label "\\text{uniqueness of pairing}"]
theorem pair_unique (h : X → Product)
    (hl : ∀ x, (h x).left = f x) (hr : ∀ x, (h x).right = g x) : h = pair := by
  funext x
  calc
    h x = ⟨(h x).left, (h x).right⟩ := by cases h x; rfl
    _ = pair x := by simp only [pair, hl x, hr x]

/-- The universal property quantifies over every test object T, not only demo X. -/
def lift {T : Type} (u : T → A) (v : T → B) (t : T) : Product := ⟨u t, v t⟩

@[viz_label "\\pi_1 \\circ \\langle u,v\\rangle = u"]
theorem left_lift {T : Type} (u : T → A) (v : T → B) (t : T) :
    (lift u v t).left = u t := rfl

@[viz_label "\\pi_2 \\circ \\langle u,v\\rangle = v"]
theorem right_lift {T : Type} (u : T → A) (v : T → B) (t : T) :
    (lift u v t).right = v t := rfl

@[viz_label "\\text{product universal property for every }T"]
theorem lift_unique {T : Type} (u : T → A) (v : T → B) (h : T → Product)
    (hl : ∀ t, (h t).left = u t) (hr : ∀ t, (h t).right = v t) : h = lift u v := by
  funext t
  calc
    h t = ⟨(h t).left, (h t).right⟩ := by cases h t; rfl
    _ = lift u v t := by simp only [lift, hl t, hr t]


/-- Proof-backed visualization of the product construction. -/
theorem productWitness : Cateye.IsProduct A B Product Product.left Product.right where
  universal _T u v := ⟨lift u v, left_lift u v, right_lift u v, fun h hl hr => lift_unique u v h hl hr⟩

/-- A product is the limit of the discrete two-object diagram. -/
def diagram : Cateye.FiniteDiagram 2 0 where
  obj := Fin.cases A (fun _ => B)
  source := Fin.elim0
  target := Fin.elim0
  map e := Fin.elim0 e

def legs : (i : Fin 2) → Product → diagram.obj i :=
  Fin.cases Product.left (fun _ => Product.right)

theorem limitWitness : Cateye.IsLimit diagram Product legs where
  commutes e := Fin.elim0 e
  universal _T cone _ := by
    refine ⟨lift (cone 0) (cone 1), ?_, ?_⟩
    · intro i t
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · have hj : j = 0 := Subsingleton.elim j 0
        subst j
        rfl
    · intro k hk
      exact lift_unique (cone 0) (cone 1) k (hk 0) (hk 1)

end Demos.Product

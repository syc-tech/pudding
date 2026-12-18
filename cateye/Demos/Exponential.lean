import Cateye

/-! B^A in Set, for a two-element A and a three-element B.
A function A → B is represented by its two outputs. This is the full nine-element
function set, not a subset of chosen functions. The to/from-function laws prove
that this concrete table representation is equivalent to the function type. -/
namespace Demos.Exponential

@[viz_label "A"]
inductive A where | zero | one
@[viz_label "B"]
inductive B where | red | green | blue
@[viz_label "X"]
inductive X where | left | right

@[viz_label "B^A"]
structure Exponential where
  atZero : B
  atOne : B

attribute [viz_label "\\mathrm{ev}_0"] Exponential.atZero
attribute [viz_label "\\mathrm{ev}_1"] Exponential.atOne

@[viz_label "X \\times A"]
structure Product where
  x : X
  a : A

@[viz_label "B^A \\times A"]
structure EvaluationInput where
  fn : Exponential
  argument : A

attribute [viz_label "\\pi_X"] Product.x
attribute [viz_label "\\pi_A"] Product.a
attribute [viz_label "\\pi_{B^A}"] EvaluationInput.fn
attribute [viz_label "\\pi_A"] EvaluationInput.argument

def toFunction (f : Exponential) : A → B
  | .zero => f.atZero
  | .one => f.atOne

def ofFunction (f : A → B) : Exponential := ⟨f .zero, f .one⟩

@[viz_label "\\mathrm{ev}"]
def evaluate (p : EvaluationInput) : B := toFunction p.fn p.argument

/-- Currying and uncurrying work for any function of the indicated types. -/
def curry (f : Product → B) (x : X) : Exponential := ⟨f ⟨x, .zero⟩, f ⟨x, .one⟩⟩
def uncurry (k : X → Exponential) (p : Product) : B := evaluate ⟨k p.x, p.a⟩

@[viz_label "f"]
def sampleMap : Product → B
  | ⟨.left, .zero⟩ => .red
  | ⟨.left, .one⟩ => .green
  | ⟨.right, .zero⟩ => .green
  | ⟨.right, .one⟩ => .blue

@[viz_label "\\Lambda f"]
def transpose (x : X) : Exponential := curry sampleMap x

@[viz_label "\\Lambda f \\times \\mathrm{id}_A"]
def mapWithArgument (p : Product) : EvaluationInput := ⟨transpose p.x, p.a⟩

@[viz_label "B^A \\cong (A \\to B)"]
theorem of_to (f : Exponential) : ofFunction (toFunction f) = f := by
  cases f
  rfl

@[viz_label "\\text{every function is represented}"]
theorem to_of (f : A → B) : toFunction (ofFunction f) = f := by
  funext a
  cases a <;> rfl

@[viz_label "\\mathrm{uncurry}(\\mathrm{curry}(f)) = f"]
theorem uncurry_curry (f : Product → B) : uncurry (curry f) = f := by
  funext p
  cases p with
  | mk x a => cases a <;> rfl

@[viz_label "\\mathrm{curry}(\\mathrm{uncurry}(k)) = k"]
theorem curry_uncurry (k : X → Exponential) : curry (uncurry k) = k := by
  funext x
  change Exponential.mk (k x).atZero (k x).atOne = k x
  cases k x
  rfl

@[viz_label "\\mathrm{ev} \\circ (\\Lambda f \\times \\mathrm{id}_A) = f"]
theorem evaluation_triangle (p : Product) : evaluate (mapWithArgument p) = sampleMap p := by
  exact congrFun (uncurry_curry sampleMap) p

@[viz_label "\\text{uniqueness of transpose}"]
theorem transpose_unique (k : X → Exponential)
    (h : ∀ p, evaluate ⟨k p.x, p.a⟩ = sampleMap p) : k = transpose := by
  have hk : uncurry k = sampleMap := funext h
  calc
    k = curry (uncurry k) := (curry_uncurry k).symm
    _ = curry sampleMap := congrArg curry hk
    _ = transpose := rfl

/-- Full currying for an arbitrary test set T, using the ordinary Cartesian product. -/
def currySet {T : Type} (f : T × A → B) (t : T) : Exponential :=
  ⟨f (t, .zero), f (t, .one)⟩
def uncurrySet {T : Type} (k : T → Exponential) (p : T × A) : B :=
  toFunction (k p.1) p.2

@[viz_label "\\mathrm{Hom}(T\\times A,B) \\cong \\mathrm{Hom}(T,B^A)"]
theorem uncurry_curry_set {T : Type} (f : T × A → B) : uncurrySet (currySet f) = f := by
  funext p
  cases p with
  | mk t a => cases a <;> rfl

@[viz_label "\\text{inverse currying for every }T"]
theorem curry_uncurry_set {T : Type} (k : T → Exponential) : currySet (uncurrySet k) = k := by
  funext t
  change Exponential.mk (k t).atZero (k t).atOne = k t
  cases k t
  rfl

@[viz_label "\\text{exponential universal property for every }T"]
theorem curry_set_unique {T : Type} (f : T × A → B) (k : T → Exponential)
    (h : ∀ p, toFunction (k p.1) p.2 = f p) : k = currySet f := by
  have hk : uncurrySet k = f := funext h
  calc
    k = currySet (uncurrySet k) := (curry_uncurry_set k).symm
    _ = currySet f := congrArg currySet hk

end Demos.Exponential

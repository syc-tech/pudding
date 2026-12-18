import Cateye
import Init.Data.Nat.Gcd

/-!
# A categorical diagram backed by Lean's original Euclidean algorithm proofs

These are new adapters around the unchanged standard-library results
`Nat.gcd_rec`, `Nat.gcd_comm`, and `Nat.gcd_mul_left` from Lean v4.35.0:
https://github.com/leanprover/lean4/blob/v4.35.0/src/Init/Data/Nat/Gcd.lean
The arrows are functions between infinite types; the theorems certify the
commuting triangles and invariance of the Euclidean step.
-/
namespace Demos.Euclid

@[viz_label "\\mathbb{N}^2"]
structure Pair where
  left : Nat
  right : Nat

@[viz_label "\\mathbb{N} \\times \\mathbb{N}^2"]
structure ScaledPair where
  factor : Nat
  pair : Pair

@[viz_label "\\gcd"]
def gcd (p : Pair) : Nat := Nat.gcd p.left p.right

@[viz_label "\\mathrm{step}"]
def step (p : Pair) : Pair := ⟨p.right % p.left, p.left⟩

@[viz_label "\\mathrm{swap}"]
def swap (p : Pair) : Pair := ⟨p.right, p.left⟩

@[viz_label "\\mathrm{scale}"]
def scale (p : ScaledPair) : Pair := ⟨p.factor * p.pair.left, p.factor * p.pair.right⟩

@[viz_label "k\\cdot\\gcd"]
def scaledGcd (p : ScaledPair) : Nat := p.factor * gcd p.pair

@[viz_label "\\gcd\\circ\\mathrm{step}=\\gcd"]
theorem step_preserves_gcd (p : Pair) : gcd (step p) = gcd p :=
  (Nat.gcd_rec p.left p.right).symm

@[viz_label "\\gcd\\circ\\mathrm{swap}=\\gcd"]
theorem swap_preserves_gcd (p : Pair) : gcd (swap p) = gcd p :=
  Nat.gcd_comm p.right p.left

@[viz_label "\\gcd\\circ\\mathrm{scale}=k\\cdot\\gcd"]
theorem scale_preserves_gcd (p : ScaledPair) : gcd (scale p) = scaledGcd p :=
  Nat.gcd_mul_left p.factor p.pair.left p.pair.right

end Demos.Euclid

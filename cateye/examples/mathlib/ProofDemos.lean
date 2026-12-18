import Cateye
import Mathlib.SetTheory.Cardinal.SchroederBernstein
import Lean.Elab.Tactic.Omega

/-!
# A categorical example backed by mathlib's Schröder–Bernstein theorem

The original proof is imported unchanged from mathlib v4.35.0:
https://github.com/leanprover-community/mathlib4/blob/v4.35.0/Mathlib/SetTheory/Cardinal/SchroederBernstein.lean

The declarations below are a Cateye adapter, not a copy of the upstream proof.
They instantiate the theorem on two infinite sets, expose actual functions as
arrows, and use the resulting equivalence to prove the inverse laws.
-/
namespace ProofDemos.SchroederBernstein

@[viz_label "\\mathbb{N}"]
structure A where
  value : Nat

@[viz_label "\\mathbb{N} \\times \\mathbf{2}"]
structure B where
  value : Nat
  bit : Bool

@[viz_label "f"]
def embed (a : A) : B := ⟨a.value, false⟩

@[viz_label "g"]
def encode (b : B) : A := ⟨2 * b.value + if b.bit then 1 else 0⟩

@[viz_label "f\\text{ is injective}"]
theorem embed_injective : Function.Injective embed := by
  intro a b h
  cases a
  cases b
  cases h
  rfl

@[viz_label "g\\text{ is injective}"]
theorem encode_injective : Function.Injective encode := by
  rintro ⟨n, b⟩ ⟨m, c⟩ h
  have eq : 2 * n + (if b then 1 else 0) = 2 * m + (if c then 1 else 0) := congrArg A.value h
  cases b <;> cases c <;> simp_all [Bool.false_eq_true] <;> omega

/-- This invokes the full upstream proof, not a replacement bijection proof.
The inspector exposes the original theorem as supporting evidence. -/
@[viz_label "\\text{Schröder–Bernstein existence}"]
theorem bijection_exists : ∃ h : A → B, Function.Bijective h ∧ ∀ _a : A, True :=
  Function.Embedding.schroeder_bernstein_of_rel embed_injective encode_injective
    (fun _ _ => True) (fun _ => True.intro) (fun _ => True.intro)

noncomputable def equivalence : A ≃ B :=
  Equiv.ofBijective (Classical.choose bijection_exists) (Classical.choose_spec bijection_exists).1

@[viz_label "h"]
noncomputable def forward (a : A) : B := equivalence a

@[viz_label "h^{-1}"]
noncomputable def backward (b : B) : A := equivalence.symm b

@[viz_label "h^{-1} \\circ h = \\mathrm{id}"]
theorem backward_forward (a : A) : backward (forward a) = a := equivalence.symm_apply_apply a

@[viz_label "h \\circ h^{-1} = \\mathrm{id}"]
theorem forward_backward (b : B) : forward (backward b) = b := equivalence.apply_symm_apply b

/-- This certifies h and its inverse, not the original injections f and g. -/
theorem isomorphismWitness : Cateye.IsIsomorphism A B forward backward where
  left_inverse := backward_forward
  right_inverse := forward_backward

end ProofDemos.SchroederBernstein

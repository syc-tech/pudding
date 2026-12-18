import Cateye

namespace UnrelatedProofs

theorem roundTrip (A B : Type) (f : A → B) (g : B → A) (x : A) :
    ∃ h : A → A, h x = g (f x) := by
  let composed : A → A := fun a => g (f a)
  exact ⟨composed, rfl⟩

theorem distinctContexts (A : Type) (x y : A) :
    (∃ f : Nat → A, True) ∧ (∃ g : Nat → A, True) :=
  ⟨⟨fun _ => x, True.intro⟩, ⟨fun _ => y, True.intro⟩⟩

theorem partialFunction (A B : Type) : ∃ f : A → B, True := by
  let missing : A → B := by sorry
  exact ⟨missing, True.intro⟩

theorem independentFunction (A : Type) (x : A) : ∃ f : A → A, f x = x ∧ False := by
  let identity : A → A := fun y => y
  exact ⟨identity, rfl, by sorry⟩

theorem capturedProof (A : Type) (x : A) : ∃ f : Nat → A, True := by
  have equality : A = A := by sorry
  let castMap : Nat → A := fun _ => Eq.mp equality x
  exact ⟨castMap, True.intro⟩

theorem dependentFunction (A : Type) (B : A → Type) (g : (a : A) → B a) : True := by
  let dependent : (a : A) → B a := fun a => g a
  have unused : dependent = g := rfl
  exact True.intro

end UnrelatedProofs

#cateye_theorem UnrelatedProofs.roundTrip to ".cateye/construction-composition.json"
#cateye_theorem UnrelatedProofs.distinctContexts to ".cateye/construction-contexts.json"
#cateye_theorem UnrelatedProofs.partialFunction to ".cateye/construction-partial.json"
#cateye_theorem UnrelatedProofs.independentFunction to ".cateye/construction-independent.json"
#cateye_theorem UnrelatedProofs.capturedProof to ".cateye/construction-captured.json"
#cateye_theorem UnrelatedProofs.dependentFunction to ".cateye/construction-dependent.json"

import Cateye

namespace ArbitraryPredicates

theorem derived (P Q : Nat → Prop) (x : Nat) (hp : P x) (hq : Q x) : True := by
  have checked : P x := hp
  exact True.intro

theorem explicit (P : Nat → Prop) (x : Nat) (hp : P x) : ∃ u : {n // P n}, True := by
  let packed : {n // P n} := ⟨x, hp⟩
  exact ⟨packed, True.intro⟩

def Positive (n : Nat) : Prop := n > 0

theorem unfinished (x : Nat) : True := by
  have evidence : Positive x := by sorry
  exact True.intro

theorem functionMembership (A : Type) (P : (Nat → A) → Prop) (x : A)
    (certificate : P (fun _ => x)) : ∃ f : Nat → A, P f := by
  let constant : Nat → A := fun _ => x
  have evidence : P constant := certificate
  exact ⟨constant, evidence⟩

theorem singleton (x : Nat) : ∃ u : {n : Nat // n = x}, True :=
  ⟨⟨x, rfl⟩, True.intro⟩

def brokenPredicate (_ : Nat) : Prop := by sorry

theorem predicateGap (x : Nat) (h : brokenPredicate x) : True := True.intro

theorem multipleEvidence (x : Nat) (h : Positive (x + 1)) : True := by
  have proved : Positive (x + 1) := Nat.zero_lt_succ x
  exact True.intro

end ArbitraryPredicates

#cateye_theorem ArbitraryPredicates.derived to ".cateye/predicate-derived.json"
#cateye_theorem ArbitraryPredicates.explicit to ".cateye/predicate-explicit.json"
#cateye_theorem ArbitraryPredicates.unfinished to ".cateye/predicate-unfinished.json"
#cateye_theorem ArbitraryPredicates.functionMembership to ".cateye/predicate-function.json"

#cateye_theorem ArbitraryPredicates.singleton to ".cateye/predicate-singleton.json"

#cateye_theorem ArbitraryPredicates.predicateGap to ".cateye/predicate-gap.json"

#cateye_theorem ArbitraryPredicates.multipleEvidence to ".cateye/predicate-multiple.json"

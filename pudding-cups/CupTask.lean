namespace PuddingCups

structure TaskSpec where
  cup : String
  eventId : String
  description : String
  required : List String
  reward : Nat

/-- A receipt for one exact submission. Applications supply the signature verification
    predicate for the task, submission ID and member key. -/
structure Fulfilled (spec : TaskSpec) (submission : String) (Goal : Sort u)
    (Verified : TaskSpec → String → Goal → String → Prop) where
  receipt : Unit
  answer : Goal
  signatures : ∀ key ∈ spec.required, Verified spec submission answer key

end PuddingCups

namespace PuddingCups

/-- The delivery ID commits to the signed offer, including its expiry and nonce. -/
structure DeliveryObligation where
  relay : String
  id : String
  recipient : String
  payloadHash : String

/-- The verifier authenticates a recipient signature over this exact delivery. -/
structure Delivered (offer : DeliveryObligation)
    (Verified : String → String → String → String → String → Prop) where
  signature : String
  acknowledged : Verified offer.recipient offer.relay offer.id offer.payloadHash signature

end PuddingCups

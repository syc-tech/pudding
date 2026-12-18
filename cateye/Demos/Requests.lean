import Cateye

namespace Demo

@[viz_label "\\mathcal{R}"]
inductive Request where
  | cached
  | fresh (attempts : Nat)
  | invalid

@[viz_label "\\mathcal{S}"]
inductive Response where
  | success
  | failure

@[viz_label "\\mathcal{V}"]
inductive Verdict where
  | accept
  | reject

attribute [viz_label "r_{\\mathrm{cached}}"] Request.cached
attribute [viz_label "r_{\\mathrm{fresh}}"] Request.fresh
attribute [viz_label "r_{\\mathrm{invalid}}"] Request.invalid

@[viz_label "\\rho"]
def respond : Request → Response
  | .cached => .success
  | .fresh _ => .success
  | .invalid => .failure

/-- A self-map gives the Request interior actual constructor-to-constructor arrows. -/
@[viz_label "\\nu"]
def normalize : Request → Request
  | .cached => .cached
  | .fresh attempts => .fresh attempts
  | .invalid => .cached

/- An unfinished constant demonstrates transitive sorry detection. -/
def pendingResponse : Response := sorry

@[viz_label "v_{\\mathrm{check}}"]
def validateRequest : Request → Response
  | .cached => .success
  | .fresh _ => pendingResponse
  | .invalid => .failure

@[viz_label "\\delta"]
def decide : Response → Verdict
  | .success => .accept
  | .failure => .reject

end Demo

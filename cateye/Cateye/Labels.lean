import Lean

open Lean

namespace Cateye

/-- An optional TeX math label used by Cateye. The declaration's Lean name is unchanged. -/
syntax (name := viz_label) "viz_label " str : attr

initialize vizLabelAttr : ParametricAttribute String ← registerParametricAttribute {
  name := `viz_label
  descr := "TeX math label for a Cateye object, morphism, or constructor"
  getParam := fun _ stx => do
    match stx with
    | `(attr| viz_label $label:str) =>
      let value := label.getString
      if value.trimAscii.toString.isEmpty then throwError "viz_label must not be empty"
      return value
    | _ => throwError "expected a viz_label string"
}

def latexLabel? (env : Environment) (decl : Name) : Option String :=
  vizLabelAttr.getParam? env decl

end Cateye

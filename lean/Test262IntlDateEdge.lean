import Test262IntlDateEdgeRun

/-!
Bind the assertions to the complete input and separately checked dateConstants.js script.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDateEdge
open Values Objects


def Pass (helper : String) (strict : Bool) (effective : String) : Prop :=
  DateConstants.Ready helper ∧ ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body helper : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (done : verify p = true) (constants : DateConstants.check helper = true)
    (mode : Bool) : Pass helper mode (script mode src) :=
  ⟨DateConstants.checked constants,_,_,lexedWith lexAll bind comment lex mode,read,verified done⟩
end JsProof.Test262.IntlDateEdge

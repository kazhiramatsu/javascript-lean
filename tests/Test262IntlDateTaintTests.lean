import Test262IntlDateTaint

set_option Elab.async false
set_option backward.match.sparseCases false
open JsProof.Test262 JsProof.Objects
namespace DateTaintExamples
open IntlDateTaint
open Intl.PrototypeTaint
open Intl.Options (field)

example : Passed bases := verified (by kernel_rfl)
example : verify ["year","month","day"] = false := by kernel_rfl
example (key : String) (v : Value) :
    set thrower (child [key]) 1 (field key) v (.object 1) 2 =
      some (.throwValue (.object (child [key]).nodes.length),
        ((child [key]).allocate {prototype:=some 2}).2) :=
  wouldThrow (original (.head _)) v
example (h : List String) : Intl.DateTaint.Format h := Intl.DateTaint.format _
example (ctx : Calls Unit) :
    let h := child ["unused","month"]
    Get ctx (Intl.EmptyOptions.fresh h) h.nodes.length (field "month") (.object h.nodes.length)
      2 (.normal .undef,Intl.EmptyOptions.fresh h) := Intl.EmptyOptions.missed ctx _ _
end DateTaintExamples

#print axioms JsProof.Test262.IntlDateTaint.passBoth
#print axioms JsProof.Test262.IntlDateTaint.verified
#print axioms JsProof.Objects.Intl.DateTaint.tick
#print axioms JsProof.Objects.Intl.DateTaint.format

import Test262TypedOtherSetSilent
import Test262TypedOtherSetLoop

/-!
Bind every parsed case and the exact effective source to all checked visits.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedOtherSet
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ header body ts p, effective = script strict (header ++ body) ∧ headerOK header = true ∧
    Scanned body ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {x : Input} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (bound : body = x.raw) (read : parse x.tokens = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) := by
  cases bound
  exact ⟨header,_,_,p,congrArg (script mode) bind,comment,x.bound,read,verified checked⟩
end JsProof.Test262.TypedOtherSet

import Test262IntlTransformRun

/-!
Separate profiles retain the precise grammar assumptions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTransform
open Values Objects


def Pass (usesRFC : Bool) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed usesRFC p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program} {usesRFC : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : verify usesRFC p = true) (mode : Bool) : Pass usesRFC mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified yes⟩

end JsProof.Test262.IntlTransform

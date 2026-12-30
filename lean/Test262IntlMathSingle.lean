import Test262IntlMathSingleRun

/-!
Bind both strictness modes and the one-part condition to the complete effective source.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlMathSingle
open Values Objects


def Pass (single : Bool) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed single p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program} {single : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : verify single p = true) (mode : Bool) : Pass single mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified yes⟩

end JsProof.Test262.IntlMathSingle

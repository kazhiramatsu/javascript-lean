import Test262IntlCollatorRequestedRun
import Test262Reflexivity
import Test262Source

/-!
Bind both locale resolution paths to the complete Script.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCollatorRequested
open Values Objects


def Pass (options : Bool) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed options p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program} {options : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : verify options p = true) (mode : Bool) : Pass options mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified yes⟩

end JsProof.Test262.IntlCollatorRequested

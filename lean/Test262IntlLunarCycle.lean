import Test262IntlLunarCycleRead
import Test262Reflexivity
import Test262Source

/-!
Tie the two rendering choices and the positive counters to both Script modes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLunarCycle
open Values (Text Number)
open Objects


def Pass (site : Site) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed site p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program} {site : Site}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : verify site p = true) (mode : Bool) : Pass site mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified yes⟩

end JsProof.Test262.IntlLunarCycle

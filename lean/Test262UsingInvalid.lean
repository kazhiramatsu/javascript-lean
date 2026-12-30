import Test262UsingInvalidRead
import Test262UsingInvalidRun
import Test262Reflexivity

/-!
Every assertion is checked and every normative failure precedes initialization, including the optional synchronous fallback lookup.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingInvalid
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def parse (t : Tokens) : Option Program := do
  let head := UsingScope.Read.asyncHead t
  return ⟨head.isSome,← Read.series head.isSome 5 (head.getD t)⟩


def Pass (helpers : Bool) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed helpers p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program} {helpers : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : verify helpers p = true) (mode : Bool) : Pass helpers mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified yes⟩

end JsProof.Test262.UsingInvalid

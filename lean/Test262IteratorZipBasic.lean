import Test262IteratorZipBasicSchedule
import Test262IteratorZipBasicRead
import Test262Reflexivity

/-!
A checked source prefix and complete parse bind all calls, loops
and expected callbacks. The batch certifies all 156 array combinations
for every such call in either effective Script.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorZipBasic
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (batch : Batch p (schedule p))
    (mode : Bool) : Pass mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,batch_verified batch⟩
end JsProof.Test262.IteratorZipBasic

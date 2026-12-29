import Test262IteratorZipPaddingScript
import Test262IteratorZipPaddingSchedule
import Test262Reflexivity

/-!
Script certificate with a separate kernel checked result for every
pair of source widths and padding lengths.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorZipPadding
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (first : before p.body = true) (batch : Batch p (schedule p))
    (mode : Bool) : Pass mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,complete first batch⟩

end JsProof.Test262.IteratorZipPadding

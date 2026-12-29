import Test262IteratorZipRowsCheck
import Test262IteratorZipRowsScript
import Test262Reflexivity

/-!
Read the whole Script, construct its inputs, run the zip consumer
and validate observations against the shared final heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorZipRows
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def Pass (helpers : Nat) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed helpers p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program} {helpers : Nat}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : verify helpers p = true) (mode : Bool) : Pass helpers mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified yes⟩

end JsProof.Test262.IteratorZipRows

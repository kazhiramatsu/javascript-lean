import Test262PromiseDictionarySurfaceRun
import Test262Reflexivity

/-!
The standard profile and the proposal-only profiles are mutually exclusive.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.PromiseDictionarySurface
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def Pass (helpers : Kind) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed helpers p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program} {helpers : Kind}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : verify helpers p = true) (mode : Bool) : Pass helpers mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified yes⟩



theorem separate {k m : Kind} {p : Program} (a : verify k p = true)
    (b : verify m p = true) : k = m :=
  (verified a).1.symm.trans (verified b).1

end JsProof.Test262.PromiseDictionarySurface

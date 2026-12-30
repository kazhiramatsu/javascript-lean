import Test262UsingAccessRun
import Test262UsingAccessRead
import Test262Reflexivity

/-!
Script binding for direct, accessor and fallback disposal. The harness mode includes deepEqual only when both getters and the dense order comparison are read from the source.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingAccess
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def Pass (helpers : Nat) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed helpers p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program} {helpers : Nat}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : verify helpers p = true) (mode : Bool) : Pass helpers mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified yes⟩

end JsProof.Test262.UsingAccess

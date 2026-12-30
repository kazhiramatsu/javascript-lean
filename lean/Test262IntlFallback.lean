import Test262IntlFallbackRun
import Test262Reflexivity

/-!
Bind both Script modes to the same feature conditional proof.
Only an implementation with the legacy fallback enabled can satisfy
these assertions. See impliesEnabled and disabled for the converse.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlFallback
open Values Objects


def Pass (which : Variant) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ (∀ enabled, Passed enabled which p ↔ enabled = true)

theorem passBoth {src header body : String} {ts : Tokens} {p : Program} {which : Variant}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : verify which p = true) (mode : Bool) : Pass which mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified yes⟩

end JsProof.Test262.IntlFallback

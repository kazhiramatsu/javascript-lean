import Test262Reflexivity
import Test262IntlIgnored

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlIgnored.Checks
open Objects Values
open Intl.Options (ascii)

open Intl.Ignored

example : verify .collator = true := by kernel_rfl
example : verify .number = true := by kernel_rfl
example : verify .date = true := by kernel_rfl
example : variants .number .number = [] := rfl
example : variants .collator .collator = [true,false] := rfl
example : variants .date .collator = [true,false] := rfl
example : variants .collator .plural = [true] := rfl
example : variants .number .relative = [true] := rfl
example (s : SymbolId) : invokeAt .relative true s false .undef home = some (.typeError,home) := rfl
example (s : SymbolId) :
    invokeAt .number true s false (.object 16) (first .number) ≠
      some (.normal (.object 17),second .number .number) := by
  obtain ⟨h,hit,_⟩ := legacyReuses (t:=.number) rfl s
  rw [show invokeAt .number true s false (.object 16) (first .number) =
      some (.normal (.object 16),h) from hit]
  intro bad;cases bad

def patch (ts : Read.Words) : Tokens := ts.map fun x => ⟨x,false⟩
example : parse (patch (Read.words .number)) = some .number := by kernel_rfl
example : parse (patch (Read.words .collator ++ [.semi])) = none := by kernel_rfl

#print axioms JsProof.Objects.Intl.Ignored.legacyReuses
#print axioms JsProof.Objects.Intl.Ignored.legacyDisabled
#print axioms JsProof.Objects.Intl.Ignored.returned
#print axioms JsProof.Test262.IntlIgnored.passBoth
end JsProof.Test262.IntlIgnored.Checks

import Test262IntlPluralNotation

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 21000
namespace JsProof.Test262.IntlPluralNotation.Tests
open Values Objects
open Intl.PluralNotation
open Intl.Options (ascii)

example : Passed .display := verified (by kernel_rfl)
example : Passed .options := verified (by kernel_rfl)
example : Query.Good ⟨.engineering,.long⟩ := each _
example : Query.Good ⟨.standard,.undef⟩ := each _
example : Query.Good ⟨.compact,.omit⟩ := each _
example : Wrapped .compact := boxed _
example : Rejected .accent := rejected _
example : Rejected .array := rejected _
example : Rejected .object := rejected _
example : (Query.mk .undef .long).expected = none := rfl
example : (Query.mk .compact .omit).expected = some (Intl.ResultTable.text "short") := rfl
example : getOption display [("compactDisplay",Intl.ResultTable.text "LONG")] =
    some (.normal .rangeError,Intl.Options.Record.initial [("compactDisplay",Intl.ResultTable.text "LONG")]) := by kernel_rfl
example : getOption mode [("notation",Intl.ResultTable.text "standard ")] =
    some (.normal .rangeError,Intl.Options.Record.initial [("notation",Intl.ResultTable.text "standard ")]) := by kernel_rfl
example : parse [⟨.word "for",false⟩] = none := by kernel_rfl
example : parse [⟨.word "const",false⟩] = none := by kernel_rfl
example : lexAll "\"ståndard\"" = .ok [⟨.str accentText,false⟩] := by kernel_rfl
example : lexAll "x\n=> x" = .ok [⟨.word "x",false⟩,⟨.arrow,true⟩,⟨.word "x",false⟩] := by kernel_rfl

end JsProof.Test262.IntlPluralNotation.Tests

#print axioms JsProof.Test262.IntlPluralNotation.passBoth
#print axioms JsProof.Test262.IntlPluralNotation.verified

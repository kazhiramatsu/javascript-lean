import Test262IntlUnbox

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 1100000
namespace JsProof.Test262.IntlUnbox.Checks
open Objects Values

example : result .big = [.tag 1,.tag 3] := rfl
example : result .number = [.value false] := rfl
example : Item.after .big (.object false) [] = [.tag 1] := rfl
example : Item.after .number (.object false) [] = [.value false] := rfl
example : wrong .big (.object true) = true := rfl
example : wrong .number .nan = false := rfl
example : wrong .text .null = true := rfl
example : Same .negZero := same _
example : Same .nan := same _
example : Fresh [] := fresh Symbols.empty_earlier
example : Ran .number [] := run _ Symbols.empty_earlier
example : Ran .big [] := run _ Symbols.empty_earlier

def accepts (x : Item) (s : String) :=
  match lexAll s with
  | .ok t => (readItem x t).any List.isEmpty
  | _ => false

example : accepts .decimal "-1234567.89 " = true := by kernel_rfl
example : accepts .decimal "-1234567.890" = false := by kernel_rfl
example : accepts (.object true) "{valueOf:function(){return/*ok*/5n;}}" = true := by kernel_rfl
example : accepts (.object true) "{valueOf:function(){return/*\\n*/5;}}" = false := by kernel_rfl
example : accepts (.object true) "{valueOf:function(){return/*\n*/5n;}}" = false := by kernel_rfl
example : accepts (.object false) "{valueOf:function(){return 5n;}}" = false := by kernel_rfl
example : accepts .symbol "Symbol('x')" = false := by kernel_rfl

end JsProof.Test262.IntlUnbox.Checks

#print axioms JsProof.Test262.IntlUnbox.passBoth
#print axioms JsProof.Test262.IntlUnbox.verified
#print axioms JsProof.Test262.IntlUnbox.converted
#print axioms JsProof.Test262.IntlUnbox.rejected
#print axioms JsProof.Test262.IntlUnbox.iterated

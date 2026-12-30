import Test262IntlCase

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCase.Tests
open Objects.Strings.SpecialCase
open Objects.Strings.Casing (Direction)

def run (s : String) := match lexAll s with
  | .ok ts => ((parse ts).map verify).getD false
  | _ => false

example : run "assert.sameValue('Iİi'.toLocaleLowerCase('az'),'ıii','case');" = true :=
  by kernel_rfl
example : run "assert.sameValue('I'.toLocaleLowerCase('tr'),'i','wrong');" = false :=
  by kernel_rfl
example : run "assert.sameValue('I'.toLocaleLowerCase('en'),'i','outside');" = false :=
  by kernel_rfl
example : run "assert.sameValue('i'.toLocaleUpperCase('az'),'İ','x');void 0;" = false :=
  by kernel_rfl

example : afterI [0x101fd,0x323,0x49] = true := by kernel_rfl
example : afterI [0x1d185,0x49] = false := by kernel_rfl
example : beforeDot [0x300,0x307] = false := by kernel_rfl
example : moreAbove [0x101fd,0x1d185] = true := by kernel_rfl
example : afterSoft [0x325,0x1d422] = true := by kernel_rfl
example : afterSoft [0x307,0x69] = false := by kernel_rfl
example : afterSoft [0x1df1a] = true := by kernel_rfl
example : transform .lithuanian .lower [0x4a,0x325,0x300,0x0049] =
    [0x6a,0x307,0x325,0x300,0x69] := by kernel_rfl
example : transform .lithuanian .upper [0xd835,0xdc22,0x323,0x307,0xdc00] =
    [0xd835,0xdc22,0x323,0xdc00] := by kernel_rfl
example : transform .turkish .lower [0x49,0xd800,0xddfd,0x307,0x49] =
    [0x69,0xd800,0xddfd,0x131] := by kernel_rfl
example : transform .turkish .lower [0x49,0x300,0x307,0x49] =
    [0x131,0x300,0x307,0x131] := by kernel_rfl
example : transform .azeri .lower [0x49,0xd800,0x307] =
    [0x131,0xd800,0x307] := by kernel_rfl
example : transform .lithuanian .lower [0xcc,0xcd,0x128] =
    [0x69,0x307,0x300,0x69,0x307,0x301,0x69,0x307,0x303] := by kernel_rfl

end JsProof.Test262.IntlCase.Tests

#print axioms JsProof.Test262.IntlCase.passBoth
#print axioms JsProof.Test262.IntlCase.verified

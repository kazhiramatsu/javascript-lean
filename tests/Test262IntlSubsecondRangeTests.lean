import Test262IntlSubsecondRange

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.IntlSubsecondRange.Tests
open Objects.Intl.Subsecond
open Objects.Intl.Subsecond.Range
open Objects.Intl.Options (ascii)
open Objects.Intl.NumberSpan (Item)

def a : Stamp := ⟨17,8,202⟩
def b : Stamp := ⟨17,8,209⟩
def c : Stamp := ⟨17,9,209⟩

example : collapse a b .undef = true := by kernel_rfl
example : collapse a b .two = true := by kernel_rfl
example : collapse a b .three = false := by kernel_rfl
example : collapse a c .undef = false := by kernel_rfl
example (period) : Objects.Intl.DateCollapse.collapses ⟨fun _ => false,false,none,period⟩
    a.civil b.civil = false := (notGuaranteed a b rfl rfl (by decide) period).2
example : (message a b .three).apply [33,45,33] =
    ascii "17:08.202!-!17:08.209" := by kernel_rfl
example : (message a b .two).apply [33] = ascii "17:08.20" := by kernel_rfl

def probeRows : List Item :=
  [⟨ascii "day",[1],.shared⟩,⟨ascii "literal",[2],.start⟩,
   ⟨ascii "literal",[3],.shared⟩,⟨ascii "literal",[4],.shared⟩]
example : Discovered probeRows [3] := discovered (by decide) (by kernel_rfl)
example : find (probeRows.take 2) = none := by kernel_rfl
example : interpolate "#02:07#04:09.1" =
    some (.twice (ascii "02:07") (ascii "04:09.1")) := by kernel_rfl
example : interpolate "#02:07##04:09" = none := by kernel_rfl

def saw (s : String) :=
  match lexAll s with
  | .ok [⟨token,_⟩] => readMessage token
  | _ => none

example : saw "`17:08${usDateRangeSeparator}17:09`" =
    some (.twice (ascii "17:08") (ascii "17:09")) := by kernel_rfl
example : saw "`17:08${unexpected}17:09`" = none := by kernel_rfl
example : saw "`17:08${usDateRangeSeparator}17:09${other}`" = none := by kernel_rfl
example : value (.str (ascii "usDateRangeSeparator")) =
    some (.text (ascii "usDateRangeSeparator")) := by kernel_rfl

def trial (parts : Bool) : Program :=
  let p : Program := ⟨a,b,c,parts,[]⟩
  {p with expected := expected p (IntlSubsecond.settings false)}
example : Passed (trial false) := verified (by kernel_rfl)
example : Passed (trial true) := verified (by kernel_rfl)
example : verify {trial false with y := c} = false := by kernel_rfl
example : verify {trial true with parts := false} = false := by kernel_rfl

#print axioms JsProof.Test262.IntlSubsecondRange.passBoth
#print axioms JsProof.Test262.IntlSubsecondRange.verified
#print axioms JsProof.Objects.Intl.Subsecond.Range.notGuaranteed
#print axioms JsProof.Objects.Intl.Subsecond.Range.discovered
end JsProof.Test262.IntlSubsecondRange.Tests

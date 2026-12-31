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

/-!
The synthetic 1 ms probe has equal displayed tenths. No interval
pattern availability assumption is needed for this case. The two real
Scripts compare different rendered fractions for every explicit setting.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSubsecondRangeAudit
open Values Objects


open Intl.DateCollapse (Policy atSecond collapses exact_criterion fraction)
open Intl.Subsecond (Stamp)
open Intl.Subsecond.Range (collapse)

def point (ms : Int) : Dates.Parts := ⟨2020,0,4,12,8,7,ms⟩

theorem samePrecision {a b : Dates.Parts} {n : Nat} (r : Policy)
    (digits : r.digits = some n) (same : atSecond a = atSecond b)
    (visible : a.ms / (10^(3-n):Int) = b.ms / (10^(3-n):Int)) :
    collapses r a b = true := by
  apply (exact_criterion same r).mpr
  right
  rw [fraction,fraction,digits]
  exact visible

theorem oneMillisecond (r : Policy) (tenths : r.digits = some 1) :
    collapses r (point 0) (point 1) = true :=
  samePrecision r tenths rfl rfl

theorem twoPlaces (r : Policy) (hundredths : r.digits = some 2) :
    collapses r (point 0) (point 1) = true :=
  samePrecision r hundredths rfl rfl

theorem sourceWindows (minute second : Nat) :
    let l := Stamp.mk minute second 234
    let r := Stamp.mk minute second 567
    collapse l r .undef = true ∧ collapse l r .one = false ∧
    collapse l r .two = false ∧ collapse l r .three = false := by
  intro l r
  have same : l.minute = r.minute ∧ l.second = r.second := ⟨rfl,rfl⟩
  unfold collapse
  rw [ite_eq_left same,ite_eq_left same,ite_eq_left same,ite_eq_left same]
  change true = true ∧ decide (234 / 100 = (567:Nat) / 100) = false ∧
    decide (234 / 10 = (567:Nat) / 10) = false ∧ decide (234 / 1 = (567:Nat) / 1) = false
  decide +kernel

end JsProof.Test262.IntlSubsecondRangeAudit

#print axioms JsProof.Test262.IntlSubsecondRangeAudit.samePrecision
#print axioms JsProof.Test262.IntlSubsecondRangeAudit.oneMillisecond
#print axioms JsProof.Test262.IntlSubsecondRangeAudit.twoPlaces
#print axioms JsProof.Test262.IntlSubsecondRangeAudit.sourceWindows

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSubsecondRange.LexTests

def accepted (template : String) : Bool :=
  let raw := "assert.sameValue(actualEntry.source,expectedEntry.source," ++ template ++ ");"
  match lexAll raw with
  | .ok tokens => match IntlDateFraction.comparison false "source" tokens with
    | some [] => true
    | _ => false
  | _ => false

example : accepted "`source for entry ${i}`" = true := by kernel_rfl
example : accepted "`source for entry ${j}`" = false := by kernel_rfl
example : accepted "`source for entry ${i+1}`" = false := by kernel_rfl
example : accepted "`value for entry ${i}`" = false := by kernel_rfl
example : accepted "'source for entry ${i}'" = false := by kernel_rfl

end JsProof.Test262.IntlSubsecondRange.LexTests
#print axioms JsProof.Test262.IntlSubsecondRange.next

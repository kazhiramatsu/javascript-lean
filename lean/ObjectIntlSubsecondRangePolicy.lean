import ObjectIntlSubsecondClock
import ObjectIntlDateCollapse

/-!
Factor the relevant-fields scan through ECMA-402 §11.5.9.
Assume no early stop before or at seconds. A missing range pattern
below seconds stops an unrequested fraction. Requested fractions
remain available. A host with no such gap need not collapse two
different millisecond readings when precision is absent.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Subsecond.Range
open DateCollapse (Policy Field fields test field collapses stopped gap atSecond)

def throughSeconds (r : Policy) : Bool → List Field → Bool
  | _,[] => true
  | prev,f::fs => !(prev && !r.pattern f) && throughSeconds r (r.pattern f) fs

structure PolicyFits (r : Policy) (s : Setting) : Prop where
  precision : r.digits = s.digits
  fields : throughSeconds r false DateCollapse.fields = true
  halt : gap r = s.digits.isNone

theorem distinguishes {r : Policy} {xs : List Field} {a b : Dates.Parts} {prev f}
    (read : throughSeconds r prev xs = true) (mem : f ∈ xs)
    (different : field r (atSecond a) f ≠ field r (atSecond b) f) :
    test r a b prev xs = false := by
  induction xs generalizing prev with
  | nil => cases mem
  | cons k ks ih =>
    rw [throughSeconds,Bool.and_eq_true,Bool.not_eq_true'] at read
    rw [test,read.1]
    change (if field r (atSecond a) k = field r (atSecond b) k then
      test r a b (r.pattern k) ks else false) = _
    split
    next same =>
      rcases List.mem_cons.mp mem with eq|later
      · subst k; exact False.elim (different same)
      · exact ih read.2 later
    · rfl

def collapse (x y : Stamp) (s : Setting) :=
  if x.minute = y.minute ∧ x.second = y.second then
    match s.digits with
    | none => true
    | some n => decide (scaled x n = scaled y n)
  else false

theorem atFraction {r : Policy} {s : Setting} (fit : PolicyFits r s)
    (x : Stamp) (n) (ok : s.digits = some n) :
    DateCollapse.fraction r x.civil = Int.ofNat (scaled x n) := by
  rw [DateCollapse.fraction,fit.precision,ok]
  change Int.ofNat x.milli / (10^(3-n) : Int) = Int.ofNat (x.milli / 10^(3-n))
  have pow : (10^(3-n) : Int) = Int.ofNat (10^(3-n)) := (Int.natCast_pow _ _).symm
  rw [pow];rfl

theorem selected {r : Policy} {s : Setting} (fit : PolicyFits r s) (x y : Stamp) :
    collapses r x.civil y.civil = collapse x y s := by
  rw [collapse]
  split
  next same =>
    have align : atSecond x.civil = atSecond y.civil := by
      rw [atSecond,atSecond,Stamp.civil,Stamp.civil,same.1,same.2]
    rw [collapses,DateCollapse.same_second align]
    change (gap r || decide (DateCollapse.fraction r x.civil = DateCollapse.fraction r y.civil)) = _
    rw [fit.halt]
    cases digits : s.digits with
    | none => rfl
    | some n =>
      rw [atFraction fit x n digits,atFraction fit y n digits]
      change decide (Int.ofNat _ = Int.ofNat _) = decide _
      exact decide_eq_decide.mpr Int.ofNat_inj
  next diff =>
    by_cases eq : x.minute = y.minute
    · exact distinguishes (f:=.second) fit.fields (by decide) (fun same =>
        diff ⟨eq,Int.ofNat_inj.mp (DateCollapse.Reading.number.inj same)⟩)
    · exact distinguishes (f:=.minute) fit.fields (by decide) (fun same =>
        eq (Int.ofNat_inj.mp (DateCollapse.Reading.number.inj same)))

def examplePolicy (s : Setting) (period : Dates.Parts → Values.Text) : Policy :=
  ⟨fun f => decide (f = .second),s.digits.isSome,s.digits,period⟩

theorem feasible (s period) : PolicyFits (examplePolicy s period) s :=
  ⟨rfl,rfl,by cases s <;> rfl⟩

theorem notGuaranteed (x y : Stamp) (minute : x.minute = y.minute)
    (second : x.second = y.second) (diff : x.milli ≠ y.milli) (period) :
    collapse x y .undef = true ∧
    collapses ⟨fun _ => false,false,none,period⟩ x.civil y.civil = false := by
  have same : atSecond x.civil = atSecond y.civil := by
    rw [atSecond,atSecond,Stamp.civil,Stamp.civil,minute,second]
  exact ⟨ite_eq_left ⟨minute,second⟩,DateCollapse.diverges same
    (fun h => diff (Int.ofNat_inj.mp h)) _ rfl rfl⟩

end JsProof.Objects.Intl.Subsecond.Range

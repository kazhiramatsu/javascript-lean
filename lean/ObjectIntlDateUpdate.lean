import ObjectDateNumber

/-!
ECMA-262 §21.4.4, getDate and setDate with a UTC host. Keep the two clock readings separate and permit either temporal order. The day of month is read from the second Date. Its successor replaces the day of the first Date, preserving that object's month and time of day modulo ordinary calendar carry.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DateUpdate
open Dates (Epoch World Parts dayMs decompose exact readUTC)
open Values (Number)
set_option exponentiation.threshold 4096

def total (p : Parts) := p.makeDay * dayMs + p.makeTime

def shifted (p : Parts) (day : Nat) := p.replace (Int.ofNat (day+1)) [] .date

def elapsed (p : Parts) (day : Nat) := (Int.ofNat (day+1)-p.day) * dayMs

theorem shift_days (p : Parts) (day : Nat) :
    (shifted p day).makeDay = p.makeDay + (Int.ofNat (day+1)-p.day) := by
  have h (b x y : Int) : b + y - 1 = b + x - 1 + (y-x) := by
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg,Int.add_right_comm _ (-1),Int.add_assoc b x,Int.add_comm x (y-x),Int.sub_add_cancel]
  exact h _ _ _

theorem carry (p : Parts) (day : Nat) :
    total (shifted p day) = total p + elapsed p day := by
  unfold total elapsed
  rw [shift_days,Int.add_mul,Int.add_right_comm]
  rfl

/-- Both Number operands and the result are positive representable integers.
    The significands at the least subnormal scale add exactly. -/
structure Successor (day : Nat) : Prop where
  before : (Number.ofNat day).finiteUnits = some (false,day * 2^1074)
  step : (Number.ofNat 1).finiteUnits = some (false,1 * 2^1074)
  result : (Number.ofNat (day+1)).finiteUnits = some (false,day * 2^1074 + 1 * 2^1074)
  recover : Dates.fromNumber (Number.ofNat (day+1)) = some (.finite (Int.ofNat (day+1)))

theorem successor {day : Nat} (small : day ≤ 31) : Successor day := by
  have bound : day+1 ≤ 2^53 := Nat.le_trans (Nat.succ_le_succ small) (by decide)
  exact ⟨Number.natural_exact (Nat.le_of_succ_le bound),Number.natural_exact (by decide),
    by rw [Number.natural_exact bound,Nat.add_mul],Dates.from_exact (z:=Int.ofNat (day+1)) bound⟩

structure Sample where
  x : Int
  y : Int
  first : Parts
  day : Nat
  deriving Repr,Lean.ToExpr

def Sample.after (s : Sample) := s.x + elapsed s.first s.day
def Sample.argument (s : Sample) := Epoch.finite (Int.ofNat (s.day+1))
def Sample.edited (s : Sample) := Epoch.clip s.after

structure Readings (s : Sample) : Prop where
  xValid : (Epoch.finite s.x).Valid
  yValid : (Epoch.finite s.y).Valid
  before : decompose s.x = some s.first
  exactInput : total s.first = s.x
  get : readUTC (.get false .date) (.finite s.y) = some (.finite (Int.ofNat s.day))
  positive : 0 < s.day
  small : s.day ≤ 31
  within : (shifted s.first s.day).within = true
  stepExact : exact ((shifted s.first s.day).makeDay * dayMs) = true
  totalExact : exact s.after = true

theorem edit {s : Sample} (ok : Readings s) :
    Dates.edit (.set false .date) (.finite s.x) [s.argument] = some (.store s.edited) := by
  have time : total (shifted s.first s.day) = s.after := by rw [carry,ok.exactInput];rfl
  have made : (shifted s.first s.day).make = some s.edited := by
    change (if (shifted s.first s.day).within && exact ((shifted s.first s.day).makeDay * dayMs) &&
      exact (total (shifted s.first s.day)) then some (Epoch.clip (total (shifted s.first s.day)))
      else none) = _
    rw [ok.within,ok.stepExact,time,ok.totalExact]
    rfl
  change Dates.change .date s.x [s.argument] = _
  rw [Dates.change,ok.before]
  change ((shifted s.first s.day).make.bind fun e => some (Dates.Edit.store e)) = _
  rw [made]; rfl

end JsProof.Objects.Intl.DateUpdate

import ObjectTemporalISO
import ObjectDate
import ObjectAssignPlan

/-! ECMA-262 §21.4.1.32.1. A signed six-digit ISO year spelling
cannot denote negative zero. This rule only covers otherwise valid
month-day and time forms. Unknown spellings produce no decision. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Objects.Dates.ForbiddenYear
open Values (Text)

def allowed (negative : Bool) (n : Nat) := !negative || n != 0

def pair (x y : Nat) : Option Nat :=
  if 48 ≤ x ∧ x < 58 ∧ 48 ≤ y ∧ y < 58 then some (10 * (x-48) + (y-48)) else none

def zone : Text → Bool
  | [] | [90] => true
  | [sign,a,b,58,c,d] =>
    decide (sign = 43 ∨ sign = 45) &&
      (pair a b).any (fun h => h < 24) && (pair c d).any (fun m => m < 60)
  | _ => false

def seconds : Text → Option (Nat × Text)
  | 58::a::b::tail => do return (← pair a b,tail)
  | tail => some (0,tail)

structure Stamp where
  day : Temporal.Date
  time : Temporal.Time
  offset : Text

def fields : Text → Option Stamp
  | 45::a::b::45::c::d::84::h::i::58::j::k::tail => do
    let (s,t) ← seconds tail
    return ⟨⟨0,← pair a b,← pair c d⟩,{hour := ← pair h i,minute := ← pair j k,second := s},t⟩
  | _ => none

def signed : Text → Option (Bool × Text)
  | 45::48::48::48::48::48::48::tail => some (true,tail)
  | 43::48::48::48::48::48::48::tail => some (false,tail)
  | _ => none

def parse (s : Text) : Option Epoch := do
  let (neg,rest) ← signed s
  let f ← fields rest
  if f.day.valid && f.time.valid && zone f.offset && !allowed neg 0 then return .invalid
  else none

def Rejected (s : Text) :=
  ∃ rest f, s = [45,48,48,48,48,48,48] ++ rest ∧ fields rest = some f ∧
    f.day.valid = true ∧ f.time.valid = true ∧ zone f.offset = true ∧ allowed true 0 = false

theorem spelling {s neg tail} (eq : signed s = some (neg,tail)) :
    s = (if neg then [45,48,48,48,48,48,48] else [43,48,48,48,48,48,48]) ++ tail := by
  unfold signed at eq
  split at eq <;> cases eq <;> rfl

theorem parse_iff {s e} : parse s = some e ↔ Rejected s ∧ e = .invalid := by
  constructor
  · intro ok
    unfold parse at ok
    obtain ⟨⟨neg,tail⟩,head,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨f,clock,ok⟩ := Assign.bind_some_iff.mp ok
    by_cases valid : (f.day.valid && f.time.valid && zone f.offset && !allowed neg 0) = true
    · rw [ite_eq_left valid] at ok
      cases ok
      rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at valid
      obtain ⟨⟨⟨day,time⟩,offset⟩,no⟩ := valid
      cases neg with
      | false => cases no
      | true => exact ⟨⟨tail,f,spelling head,clock,day,time,offset,rfl⟩,rfl⟩
    · rw [ite_eq_right valid] at ok;cases ok
  · rintro ⟨⟨tail,f,rfl,clock,day,time,offset,_⟩,rfl⟩
    change (do
      let f ← fields tail
      if f.day.valid && f.time.valid && zone f.offset && !allowed true 0 then pure Epoch.invalid
      else none) = some Epoch.invalid
    rw [clock]
    dsimp only [Bind.bind,Option.bind]
    rw [day,time,offset];rfl

theorem positive (s : Text) : parse ([43,48,48,48,48,48,48]++s) = none := by
  cases h : parse ([43,48,48,48,48,48,48]++s) with
  | none => rfl
  | some e =>
    obtain ⟨⟨_,_,bad,_⟩,_⟩ := parse_iff.mp h
    cases bad

end JsProof.Objects.Dates.ForbiddenYear

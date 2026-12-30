import Test262TemporalBagEventsSyntax
import Test262TemporalTypesDuration
import Test262TemporalInvalidInvoke
import ObjectTemporalDurationApply

/-!
ToTemporalDurationRecord reads all ten components in its own order.
Relate this order to the constructor order by field name. A supplied zero
counts as a present component. PlainTime discards the date portion only
after conversion and validation of the complete record. YearMonth accepts
the first-day projection for the ISO calendar.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBagEvents
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii)
open TemporalLex (Reader take word string endTest)
open TemporalInvalid (Realm Site Live Ready)
open TemporalTypes (TypeErrorInfo Global)
open TemporalOptions.Read (strings)
open TemporalTypes (Part durationKeys negateDuration)
open TemporalInvalid (New MemberLookup Enters)

def durationReads : Steps :=
  durationKeys.map fun k => (ascii k.name,.number)

def whole : Literal → Int
  | .integer n => n
  | _ => 0

def component : Literal → Bool
  | .integer n => decide (n.natAbs ≤ 2^53)
  | .missing => true
  | _ => false

def present : Literal → Bool
  | .integer _ => true
  | _ => false

def durationRecord (xs : List Literal) : Duration where
  days := whole ((TemporalConstruct.atIndex xs 0).getD .missing)
  hours := whole ((TemporalConstruct.atIndex xs 1).getD .missing)
  microseconds := whole ((TemporalConstruct.atIndex xs 2).getD .missing)
  milliseconds := whole ((TemporalConstruct.atIndex xs 3).getD .missing)
  minutes := whole ((TemporalConstruct.atIndex xs 4).getD .missing)
  months := whole ((TemporalConstruct.atIndex xs 5).getD .missing)
  nanoseconds := whole ((TemporalConstruct.atIndex xs 6).getD .missing)
  seconds := whole ((TemporalConstruct.atIndex xs 7).getD .missing)
  weeks := whole ((TemporalConstruct.atIndex xs 8).getD .missing)
  years := whole ((TemporalConstruct.atIndex xs 9).getD .missing)

def operand (b : Bag) := durationRecord (results b durationReads)

theorem fields (b : Bag) :
    (operand b).fields =
      ([.years,.months,.weeks,.days,.hours,.minutes,.seconds,.milliseconds,
        .microseconds,.nanoseconds] : List Part).map (fun k => whole (b.fetch (ascii k.name))) := rfl

def usable (b : Bag) (sub : Bool) : Bool :=
  let xs := results b durationReads
  verify b durationReads && xs.all component && xs.any present &&
    (operand b).valid && (!sub || (negateDuration (operand b)).valid)

structure DurationInput (b : Bag) (sub : Bool) (d : Duration) (log : Events) : Prop where
  observed : Reads b durationReads (results b durationReads) log
  exact : ∀ x, x ∈ results b durationReads → component x = true ∧ x.Exact
  nonempty : (results b durationReads).any present = true
  converted : d = durationRecord (results b durationReads)
  valid : d.valid = true
  inverted : sub = true → (negateDuration d).valid = true

variable {b : Bag} {sub : Bool} {d : Duration} {log : Events}

private theorem components {xs : List Literal} (h : xs.all component = true) :
    ∀ x, x ∈ xs → component x = true ∧ x.Exact := by
  induction xs with
  | nil => intro x m; cases m
  | cons a t ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    intro x m
    cases m with
    | tail _ later => exact ih h.2 _ later
    | head =>
      refine ⟨h.1,Literal.exact_value ?_⟩
      cases a <;> first | rfl | exact h.1

theorem inputChecked (ok : usable b sub = true) :
    DurationInput b sub (operand b) (events b durationReads) := by
  unfold usable at ok
  dsimp only at ok
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  refine ⟨verifiedReads ok.1.1.1.1,components ok.1.1.1.2,ok.1.1.2,rfl,ok.1.2,?_⟩
  intro e
  rw [e] at ok
  exact ok.2

def timePart (d : Duration) :=
  {d with years := 0, months := 0, weeks := 0, days := 0}

theorem ignores_date (d : Duration) :
    (timePart d).normalized = d.normalized - d.days * nsPerDay := by
  simp only [timePart,Duration.normalized,Int.zero_mul,Int.zero_add,Int.add_assoc]
  rw [Int.add_comm (d.days * nsPerDay),Int.add_sub_cancel]

def applied (v : Payload) (d : Duration) : Duration :=
  match v with
  | .time _ => timePart d
  | _ => d

def firstDay : Payload → Bool
  | .yearMonth date => decide (date.day = 1)
  | _ => true

end JsProof.Test262.TemporalBagEvents

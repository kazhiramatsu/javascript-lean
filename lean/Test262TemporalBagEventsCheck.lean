import Test262TemporalBagEventsDuration

/-!
Check the duration prefix independently of the overflow suffix.
Instant and PlainTime assertions determine the full returned payload.
For calendar methods the result is still required to be a successful
addition with the parsed operands, even though it is discarded.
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

def overflow : Steps := [(ascii "overflow",.text)]

def isConstrain : List Literal → Bool
  | [.text x] => decide (x = ascii "constrain")
  | _ => false

def checkKind (v : Payload) (early : Events) : Expect → Bool
  | .epoch x => decide (v = .instant x)
  | .time t => decide (v = .time t)
  | .duration => decide (v.family = .duration)
  | .civil b later => civil v.family && verify b overflow && isConstrain (results b overflow) &&
      checkLog (early ++ events b overflow) (early ++ later)

inductive Checked (v : Payload) (early : Events) : Expect → Prop where
  | epoch {x} : v = .instant x → Checked v early (.epoch x)
  | time {t} : v = .time t → Checked v early (.time t)
  | duration : v.family = .duration → Checked v early .duration
  | civil {b later} : TemporalBagEvents.civil v.family = true →
      Reads b overflow [.text (ascii "constrain")] (events b overflow) →
      early ++ events b overflow = early ++ later →
      Checked v early (.civil b later)

theorem constrain_eq {xs} (ok : isConstrain xs = true) :
    xs = [.text (ascii "constrain")] := by
  cases xs with
  | nil => cases ok
  | cons x xs =>
    cases xs <;> cases x <;> try cases ok
    rw [isConstrain,decide_eq_true_eq] at ok
    rw [ok]

variable {v y : Payload} {log : Events} {k : Expect} {p : Program}

theorem kindChecked (ok : checkKind v log k = true) : Checked v log k := by
  cases k with
  | epoch => exact .epoch (of_decide_eq_true ok)
  | time => exact .time (of_decide_eq_true ok)
  | duration => exact .duration (of_decide_eq_true ok)
  | civil b later =>
    rw [checkKind,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
    have reads := verifiedReads ok.1.1.2
    rw [constrain_eq ok.1.2] at reads
    exact .civil ok.1.1.1 reads (log_eq ok.2)

def outcomes (p : Program) (v : Payload) :=
  DurationTime.shift v p.sub (applied v (operand p.fields))

def check (p : Program) :=
  p.site.target.admitted && usable p.fields p.sub &&
    checkLog (events p.fields durationReads) p.expected &&
    p.input.evaluate.any (fun v =>
      firstDay v && (outcomes p v).any (fun y => checkKind y p.expected p.kind))

structure Evaluation (p : Program) (v y : Payload) : Prop where
  target : p.site.target.Listed
  source : p.input.evaluate = some v
  valid : p.input.Valid v
  start : firstDay v = true
  converted : DurationInput p.fields p.sub (operand p.fields) p.expected
  arithmetic : DurationTime.Shift p.sub (applied v (operand p.fields)) v y
  checked : Checked y p.expected p.kind

theorem evaluated (ok : check p = true) : ∃ v y, Evaluation p v y := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨listed,good⟩,prefixOk⟩,accepted⟩ := ok
  have duration := inputChecked good
  rw [log_eq prefixOk] at duration
  cases first : p.input.evaluate with
  | none => rw [first] at accepted; cases accepted
  | some v =>
    rw [first] at accepted
    change (firstDay v && (outcomes p v).any _) = true at accepted
    rw [Bool.and_eq_true] at accepted
    obtain ⟨day,last⟩ := accepted
    cases step : outcomes p v with
    | none => rw [step] at last; cases last
    | some y =>
      rw [step] at last
      exact ⟨v,y,TemporalBuiltin.listed listed,first,TemporalConstruct.valid first,day,
        duration,DurationTime.shifted step,kindChecked last⟩

end JsProof.Test262.TemporalBagEvents

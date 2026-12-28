import ObjectTemporalRenderFields

/-!
A checked inverse for every supported ISO spelling. Reuse the
independent Temporal scanner and recover the precise payload of the
rounded value. MonthDay and YearMonth expose only visible fields.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 25000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Render
open Rounding (Civil orient toward)
open Options (Measure ascii)
open Values (Text)

def encode (p : Precision) : Payload → Option Text
  | .instant n => (Rounding.utc n).map (fun c => combined p c ++ [90])
  | .zonedUTC n => (Rounding.utc n).map (fun c => combined p c ++ ascii "+00:00[UTC]")
  | .date d => some (date d)
  | .time t => some (time p t)
  | .dateTime d t => some (combined p ⟨d,t⟩)
  | .monthDay d => some (monthDay d)
  | .yearMonth d => some (yearMonth d)
  | .duration _ => none

def view : Payload → Payload
  | .yearMonth d => .yearMonth {d with day := 1}
  | .monthDay d => .monthDay {d with year := 1972}
  | val => val

def equal : Payload → Payload → Bool
  | .instant a,.instant b | .zonedUTC a,.zonedUTC b => decide (a = b)
  | .date a,.date b | .yearMonth a,.yearMonth b | .monthDay a,.monthDay b => decide (a = b)
  | .time a,.time b => decide (a = b)
  | .dateTime a t,.dateTime b u => decide (a = b ∧ t = u)
  | _,_ => false

theorem same {a b : Payload} (h : equal a b = true) : a = b := by
  unfold equal at h
  split at h
  all_goals first
    | cases h
    | rw [of_decide_eq_true h]
    | obtain ⟨rfl,rfl⟩ := of_decide_eq_true h; rfl

def checkISO (p : Precision) (v : Payload) (s : Text) :=
  (encode p v).any (fun text => decide (text = s)) &&
    (ISO.convert v.family s).any (fun r => decide (r.zone = .utc) && equal r.payload (view v))

structure Encoded (p : Precision) (v : Payload) (s : Text) : Prop where
  ascii : encode p v = some s
  parsed : ISO.Parsed v.family s ⟨view v,.utc⟩

theorem checkedISO {p v s} (h : checkISO p v s = true) : Encoded p v s := by
  obtain ⟨format,parse⟩ := Bool.and_eq_true_iff.mp h
  cases first : encode p v <;> rw [first] at format
  · cases format
  cases second : ISO.convert v.family s with
  | none => rw [second] at parse; cases parse
  | some reading =>
    rw [second] at parse
    obtain ⟨zone,payload⟩ := Bool.and_eq_true_iff.mp parse
    have ok := ISO.parsed second
    have eq : reading = ⟨view v,.utc⟩ := by
      rw [← same payload,← of_decide_eq_true zone]
    rw [eq] at ok
    exact ⟨first.trans (congrArg some (of_decide_eq_true format)),ok⟩

end JsProof.Objects.Temporal.Render

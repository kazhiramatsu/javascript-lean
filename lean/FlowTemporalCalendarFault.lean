import FlowTemporalCalendarHost
import FlowTemporalInvalidThrow

/-!
Determine the actual fault before reading the expected exception. A
non-text field inspects its payload in the current world. Calendar
names are tested against both routes of the chosen host.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarComposition
open Objects Objects.Temporal TemporalCalendar
open TemporalInvalid (Site Fixture Attempt Ready)
open TemporalTypes (Fault Part Bag Global TypeErrorInfo)
open GeneratorMeta (V num key)
open Values (Text Datum)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w t u z : World S} {r : TemporalInvalid.Realm} {strict field : Bool}
  {i j a : ObjectId} {p : TemporalCalendar.Program} {e : TypeErrorInfo} {env : CalendarId.Host}
  {x v : V} {f : Fault} {c : Cell} {cells : List Cell} {step : Attempt}

open TemporalInvalidComposition (test_step)

def wrong (w : World S) : V → Bool
  | .primitive d => kind d
  | .symbol _ => true
  | .object i => (w.heap.node i).isSome &&
      match w.internal i with
      | none => true
      | some v => decide (v.family = .duration)

theorem wrong_iff : wrong w x = true ↔ Wrong w x := by
  constructor
  · intro ok
    cases x with
    | primitive => exact .primitive ok
    | symbol => exact .symbol
    | object i =>
      rw [wrong,Bool.and_eq_true] at ok
      cases node : w.heap.node i with
      | none => rw [node] at ok; cases ok.1
      | some o =>
        cases seen : w.internal i with
        | none => exact .missing node seen
        | some v =>
          rw [seen] at ok
          exact .duration node seen (of_decide_eq_true ok.2)
  · intro h
    cases h with
    | primitive h => exact h
    | symbol => rfl
    | missing node slot => rw [wrong,node,slot]; rfl
    | duration node slot family =>
      rw [wrong,node,slot]
      exact (Bool.and_eq_true _ _).mpr ⟨rfl,decide_eq_true family⟩

def classify (env : CalendarId.Host) (field : Bool) (x : V) : Code S Fault :=
  match x with
  | .primitive (.text src) =>
    seq (ensure (!(resolves env field src))) (.done .range)
  | _ => .read fun w => seq (ensure (field && wrong w x)) (.done .type)

theorem classify_sound (run : Runs sys (classify env field x) w f t) :
    Failure env w field x f ∧ w = t := by
  unfold classify at run
  split at run
  · obtain ⟨notFound,done⟩ := test_step.mp run
    cases done
    rw [Bool.not_eq_true'] at notFound
    exact ⟨.name fun h => Bool.false_ne_true (notFound.symm.trans (resolves_iff.mpr h)),rfl⟩
  · obtain ⟨bad,done⟩ := test_step.mp (Runs.read_iff.mp run)
    cases done
    obtain ⟨rfl,yes⟩ := (Bool.and_eq_true _ _).mp bad
    exact ⟨.wrong (wrong_iff.mp yes),rfl⟩

theorem classify_iff : Runs sys (classify env field x) w f t ↔
    Failure env w field x f ∧ w = t := by
  refine ⟨classify_sound,?_⟩
  rintro ⟨result,rfl⟩
  cases result with
  | name no =>
    exact test_step.mpr ⟨(Bool.not_eq_true' _).mpr
      (Bool.eq_false_iff.mpr fun h => no (resolves_iff.mp h)),.done⟩
  | wrong h =>
    have yes := wrong_iff.mpr h
    unfold classify
    split
    · cases yes
    · exact .read (test_step.mpr ⟨(Bool.and_eq_true _ _).mpr ⟨rfl,yes⟩,.done⟩)

end JsProof.Test262.TemporalCalendarComposition

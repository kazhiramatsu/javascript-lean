import FlowTemporalCalendarInputResult
import FlowTemporalCalendarFault

/-!
Bare constructor names are normalized to lower case. The instance
route also accepts a calendar extracted from a recognized date or time.
A missing calendar and an invalid argument type are different abrupt
completions, including in hosts that support only the mandatory ISO name.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarInputComposition
open Objects Objects.Temporal TemporalCalendarInput
open TemporalInvalid (Realm Ready text)
open TemporalTypes (Fault TypeErrorInfo)
open TemporalCalendar (Cell Row Sample)
open GeneratorMeta (V key ascii)
open Values (Text Number)
open TemporalConstruct (Input Literal)
open TemporalFuture (calendarIndex literals)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff bind_iff
  checkAt checkAt_iff path path_iff binding binding_iff)
open TemporalInvalidComposition (test_step)
open Flow (Runs)
variable {S : Type} {w t u z h : World S} {r : Realm} {p : TemporalCalendarInput.Program}
  {strict : Bool} {sys : Machine S} {i j k n m : Nat} {global : Object}
  {x y : Text} {args : List V} {f : Family} {v : Payload} {env : CalendarId.Host}
  {a : Intrinsics} {q : Route} {l d : List Literal} {arg : V} {fault : Fault}
open TemporalTextComposition (pick pick_iff)
open TemporalFutureComposition (resolve resolve_iff gate gate_iff Enters getter getter_iff)


open TemporalCalendarComposition (resolves resolves_iff wrong wrong_iff)
open CalendarInput (usesISO Available Derivation)
variable {method : Bool}

def available (env : CalendarId.Host) (method : Bool) (s : Text) : Bool :=
  if method then resolves env true s else env.has (s.map ISO.lowerASCII)

theorem available_iff : available env method x = true ↔ Available env method x := by
  cases method with
  | false => rfl
  | true => exact resolves_iff

theorem recognized (ok : Derivation env x method) : Available env method x := by
  cases ok with
  | identifier lower has =>
    change env.has _ = _
    rw [lower]
    exact has
  | extracted _ has | time _ _ _ _ has => exact has

def accept (env : CalendarId.Host) (method : Bool) (s : Text) : Code S Unit :=
  seq (ensure (usesISO method s)) (ensure (available env method s))

theorem accept_iff : Runs sys (accept env method x) w () t ↔
    usesISO method x = true ∧ Derivation env x method ∧ w = t := by
  rw [accept,test_step,ensure_iff,available_iff]
  exact ⟨fun ⟨ok,_,eq⟩ => ⟨ok,CalendarInput.iso ok _,eq⟩,
    fun ⟨ok,yes,eq⟩ => ⟨ok,recognized yes,eq⟩⟩

def invalid (env : CalendarId.Host) (method : Bool) (x : V) : Code S Fault :=
  match x with
  | .primitive (.text s) =>
    seq (ensure (!(available env method s))) (.done .range)
  | _ => .read fun w => seq (ensure (wrong w x)) (.done .type)

theorem invalid_iff : Runs sys (invalid env method arg) w fault t ↔
    Invalid env method w arg fault ∧ w = t := by
  constructor
  · intro run
    unfold invalid at run
    split at run
    · obtain ⟨no,done⟩ := test_step.mp run
      cases done
      rw [Bool.not_eq_true'] at no
      exact ⟨.unavailable fun h => Bool.false_ne_true (no.symm.trans (available_iff.mpr h)),rfl⟩
    · rw [Runs.read_iff,test_step] at run
      obtain ⟨bad,done⟩ := run
      cases done
      exact ⟨.wrong (wrong_iff.mp bad),rfl⟩
  · rintro ⟨h,rfl⟩
    cases h with
    | unavailable no =>
      exact test_step.mpr ⟨(Bool.not_eq_true' _).mpr
        (Bool.eq_false_iff.mpr fun yes => no (available_iff.mp yes)),.done⟩
    | wrong wrong =>
      have yes := wrong_iff.mpr wrong
      unfold invalid
      split
      · cases yes
      · exact .read (test_step.mpr ⟨yes,.done⟩)

end JsProof.Test262.TemporalCalendarInputComposition

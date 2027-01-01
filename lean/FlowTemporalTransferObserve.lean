import FlowTemporalTransferZoned
import FlowTemporalTransferFormat
import FlowTemporalZoneOutcome

/-!
Discriminate identifier parsing from time-zone parsing and choose
the resulting operation. A formatter cannot allocate a zoned result.
Malformed labels must be matched by the caught RangeError path and
an unsupported input cannot furnish any trace.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalTransferComposition
open Objects Objects.Temporal TemporalTransfer
open Values (Number Text)
open TemporalConstruct (Input)
open Objects.Temporal.Transfer (Method classify epoch ready suffix six)
open Objects.Temporal.ZoneString (Zone Verdict label)
open ISO.Bounds (zoneNS)
open GeneratorMeta (V key ascii)
open TemporalZone (Expected Form Action Zones)
open TemporalInvalid (Realm text)
open Flow (Runs)
open TemporalWorld (Machine ensure ensure_iff)
open TemporalZoneComposition (Models Plan Code Trace seq seq_iff bind_iff lift lift_iff lifted_step
  unchanged unchangedLabels chain Preserved Executes models_iff)
variable {S A : Type} {sys : Machine S} {w t u : World S} {i j : Nat} {n : Int}
  {zs zt zu : Zones} {r : Realm} {e : Endpoints} {strict : Bool} {global : Object}
  {x y : Text} {z : Zone} {m : Method} {v : Option Payload} {a : Action}
  {p : TemporalTransfer.Program} {b : Block} {name : String} {expected : Text}


def receive (strict : Bool) (global : Object) (r : Realm) (e : Endpoints) (m : Method)
    (v : Option Payload) (z : Zone) (name : String) (expected : Text) : Plan S :=
  if m = .format then lift (formatValue strict global r v z name expected)
  else zoned strict global r e m v z name expected

def observe (strict : Bool) (global : Object) (r : Realm) (e : Endpoints) (m : Method)
    (v : Option Payload) (a : Action) (x : Text) : Plan S :=
  match classify m x with
  | none => .blocked "unsupported time zone"
  | some (.invalid _) => TemporalZoneComposition.expect r a
  | some (.valid z) =>
    match a with
    | .observed name expected => receive strict global r e m v z name (expected.value x)
    | _ => .blocked "the expected exception was not raised"

theorem receive_sound {wanted : Expected} (ok : classify m x = some (.valid z))
    (run : Trace (receive strict global r e m v z name (wanted.value x)) w zs () t zt) :
    Observation strict r e m v x w t (.observed name wanted) ∧ Preserved w zs t zt := by
  unfold receive at run
  split at run
  · rename_i eq
    obtain ⟨ran,rfl⟩ := lift_iff.mp run
    have formatted := format_iff.mp ran
    exact ⟨.rendered eq ok (Transfer.bounded ok) formatted,unchangedLabels (format_frame formatted) zs⟩
  · obtain ⟨result,keep⟩ := zoned_iff.sound run
    exact ⟨.received ok (Transfer.bounded ok) result,keep⟩

theorem observe_iff : Models (S:=S) (observe strict global r e m v a x)
    (fun w t => Observation strict r e m v x w t a) where
  sound := by
    intro w zs t zt run
    unfold observe at run
    cases ok : classify m x with
    | none =>
      rw [ok,TemporalZoneComposition.Trace,Flow.Counter.trace_iff] at run
      cases run
    | some result =>
      rw [ok] at run
      cases result with
      | invalid why =>
        obtain ⟨rfl,caught,rfl⟩ := TemporalZoneComposition.expect_iff.mp run
        exact ⟨.rejected ok caught,
          unchangedLabels (TemporalFutureComposition.exception caught).extendsHeap zs⟩
      | valid z =>
        cases a with
        | observed => exact receive_sound ok run
        | normal | raises =>
          rw [TemporalZoneComposition.Trace,Flow.Counter.trace_iff] at run
          cases run
  complete := by
    intro w zs t given
    unfold observe
    cases given with
    | rejected bad caught =>
      rw [bad]
      exact ⟨zs,TemporalZoneComposition.expect_iff.mpr ⟨rfl,caught,rfl⟩⟩
    | received ok _ out =>
      rw [ok]
      dsimp only
      rw [receive,ite_eq_right (non_format out)]
      exact zoned_iff.complete out
    | rendered fmt ok _ out =>
      rw [ok]
      dsimp only
      rw [receive,ite_eq_left fmt]
      exact ⟨zs,lift_iff.mpr ⟨format_iff.mpr out,rfl⟩⟩

end JsProof.Test262.TemporalTransferComposition

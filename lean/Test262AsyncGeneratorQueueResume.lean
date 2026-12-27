import Test262AsyncGeneratorQueueRequest

/-!
Throw bypasses Await. Return injects its completion only after Await. A throw on the unwrap path can reach catch. Yielding from finally preserves the original completion until a normal next, while another abrupt request replaces it.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorQueue
open Async (Outcome)
variable (id : Nat)

theorem skip_start (body : SourceBody) (reason : Reason) :
    beginRequest id (.start body) (.raise reason) = finish (.raise (reason.value id)) := rfl

theorem pending_is_reason (body : SourceBody) :
    beginRequest id (.start body) (.raise .promise) =
      ⟨.answer .completed (.reject (.promise 0)),none⟩ := rfl

theorem completed_throw (reason : Reason) :
    beginRequest id .completed (.raise reason) = finish (.raise (reason.value id)) := rfl

theorem completed_next :
    beginRequest id .completed .next = ⟨.answer .completed (.item Async.undef true),none⟩ := rfl

theorem awaiting_return (position : Cursor) :
    beginRequest id position .wait = ⟨.pause .external position.returning,none⟩ := rfl

theorem unwrap_before_handler (handler : Cleanup) (out : Outcome) :
    resume id (.body handler : Cursor).returning out = handle id handler (Exit.received out) := rfl

theorem catch_success (expected : Values.Datum) (e : Async.Value) :
    handle id (.recover expected) (.raise e) =
      ⟨.pause (.scalar expected) .finish,some e⟩ ↔ e = .object 0 := by
  rw [handle]
  cases same : e.same (.object 0) with
  | true => exact ⟨fun _ => (Async.Value.same_iff _ _).mp same,fun _ => rfl⟩
  | false =>
    constructor
    · intro h; cases h
    · intro eq
      have ok := (Async.Value.same_iff _ _).mpr eq
      rw [same] at ok; cases ok

theorem catch_rejection (x : Values.Datum) (e : Async.Value) :
    resume id (.unwrap (.recover x)) (.rejected e) =
      ⟨.pause (.scalar x) .finish,some e⟩ ↔ e = .object 0 :=
  catch_success id x e

theorem catch_skips_return (x : Values.Datum) (v : Async.Value) :
    resume id (.unwrap (.recover x)) (.fulfilled v) = finish (.ret v) := rfl

theorem save_completion (out : Exit) (x : Values.Datum) :
    handle id (.yielding x) out =
      ⟨.pause (.scalar x) (.yielding (.cleanup out)),none⟩ := rfl

theorem restore_completion (out : Exit) (v : Async.Value) (nextId : Nat) :
    resume id (.yielding (.cleanup out)) (.fulfilled v) =
      ⟨.answer (.cleanup out) (.item v false),none⟩ ∧
    beginRequest nextId (.cleanup out) .next = finish out := ⟨rfl,rfl⟩

theorem replace_completion (saved : Exit) (e : Reason) (r : Outcome) :
    beginRequest id (.cleanup saved) (.raise e) = finish (.raise (e.value id)) ∧
    beginRequest id (.cleanup saved) .wait = ⟨.pause .external .finish,none⟩ ∧
    resume id .finish r = finish (Exit.received r) := ⟨rfl,rfl,rfl⟩

theorem override_completion (saved : Exit) (v : Values.Datum) :
    handle id (.returning v) saved = ⟨.pause (.scalar v) .finish,none⟩ ∧
    handle id .throwing saved = finish (.raise (.object 0)) := ⟨rfl,rfl⟩

end JsProof.Test262.AsyncGeneratorQueue

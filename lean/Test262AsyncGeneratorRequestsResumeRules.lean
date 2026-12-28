import Test262AsyncGeneratorRequestsYieldRules
import Test262AsyncEdgeComplete

/-!
The promise delivered to a reader is tied to the identity of the
request. A producer cannot resume an idle generator or skip the queue head.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000

namespace JsProof.Test262.AsyncGeneratorRequests
open Async (Outcome unitResult)

inductive Resume (s : Stream) (fresh request : Nat) : Outcome → Stream → Ops → Prop
  | yieldItem {v tail t ops} : s.executing = true → s.buffer.pending = request :: tail →
      Pump {s with buffer := s.buffer.reply request (.item (.scalar v) false) tail}
        fresh t ops →
      Resume s fresh request (.fulfilled (.scalar v)) t
        (.settle request (.fulfilled (.object (2*request+2))) :: ops)

theorem resume_iff {s : Stream} {fresh id r t ops} :
    s.resume fresh id r = some (t,ops) ↔ Resume s fresh id r t ops := by
  constructor
  · intro h
    unfold Stream.resume at h
    obtain ⟨_,active,h⟩ := AsyncEdge.bind_some h
    cases pending : s.buffer.pending with
    | nil => rw [pending] at h; cases h
    | cons i tail =>
      rw [pending] at h
      obtain ⟨_,eq,h⟩ := AsyncEdge.bind_some h
      have same : i = id := AsyncEdge.guard_true eq
      subst id
      cases r with
      | rejected => cases h
      | fulfilled v =>
        cases v with
        | scalar x =>
          let advanced := {s with buffer := s.buffer.reply i (.item (.scalar x) false) tail}
          have result : some (s.complete fresh i tail x) = some (t,ops) := h
          have step : Pump advanced fresh (advanced.pump fresh).1 (advanced.pump fresh).2 :=
            pump_iff.mp rfl
          have out : Resume s fresh i (.fulfilled (.scalar x))
              (s.complete fresh i tail x).1 (s.complete fresh i tail x).2 :=
            .yieldItem (AsyncEdge.guard_true active) pending step
          rw [Option.some.inj result] at out
          exact out
        | _ => cases h
  · intro h
    cases h with
    | @yieldItem v tail a rest active pending next =>
      rw [Stream.resume,AsyncEdge.allowed active,pending]
      change (show Option _ from do
        guard (id = id)
        pure (s.complete fresh id tail v)) = _
      rw [AsyncEdge.allowed rfl,Stream.complete]
      dsimp only
      rw [pump_iff.mpr next]
      rfl

inductive Inspection (s : Actor) (request : Nat) : Outcome → Async.Value → Bool → Prop
  | item {v d} : s.stream.buffer.find request = some (.item v d) →
      Inspection s request (.fulfilled (.object (2*request+2))) v d

theorem inspect_iff {s request r v d} :
    inspect s request r = some (v,d) ↔ Inspection s request r v d := by
  constructor
  · intro h
    unfold inspect at h
    cases known : s.stream.buffer.find request with
    | none => rw [known] at h; cases h
    | some response =>
      rw [known] at h
      cases response with
      | reject => cases h
      | item w b =>
        obtain ⟨_,same,ok⟩ := AsyncEdge.bind_some h
        have eq : r = (AsyncGeneratorQueue.Response.item w b).result request :=
          AsyncEdge.guard_true same
        cases ok
        rw [eq]
        exact .item known
  · intro h
    cases h with
    | item found =>
      rw [inspect,found]
      change (show Option _ from do
        guard (Outcome.fulfilled (.object (2*request+2)) = Outcome.fulfilled (.object (2*request+2)))
        return (v,d)) = _
      rw [AsyncEdge.allowed rfl]
      rfl

end JsProof.Test262.AsyncGeneratorRequests

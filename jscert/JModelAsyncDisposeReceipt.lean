import JModelAsyncDisposeJobs

/-!
The VM receipt lists whole jobs, including their arguments. No
handler rewrites the delivery log. Only removal from the queue can
append to it, even when a handler registers a new subscription.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.Disposal
open Test262
open GeneratorMeta (V unpack)

variable {p : AsyncDispose.Plan} {want : List V} {s t : AsyncDispose.World} {js : List Job}

theorem settled_log {i : Nat} {out : Async.Outcome} (ok : AsyncDispose.settle s i out = some t) :
    t.extra.deliveries = s.extra.deliveries := by
  obtain ⟨_,_,eq⟩ := unpack ok
  cases eq
  rfl

theorem subscribed_log {i : Nat} {tag : AsyncDispose.Reaction}
    (ok : AsyncDispose.subscribe s i tag = some t) :
    t.extra.deliveries = s.extra.deliveries := by
  obtain ⟨_,_,eq⟩ := unpack ok
  cases eq
  rfl

theorem handled {j : Job} (ok : AsyncDispose.fire p want s j = some t) :
    t.extra.deliveries = s.extra.deliveries := by
  obtain ⟨task,outcome⟩ := j
  cases task with
  | unwrap dst =>
    exact settled_log (s:=s) (i:=dst) (out:=AsyncDispose.project outcome) ok
  | forward =>
    unfold AsyncDispose.fire at ok
    obtain ⟨_,first,second⟩ := unpack ok
    exact (settled_log second).trans (settled_log first)
  | checkError =>
    cases outcome with
    | fulfilled => cases ok
    | rejected x =>
      cases x with
      | object =>
        unfold AsyncDispose.fire at ok
        obtain ⟨_,_,finish⟩ := unpack ok
        have kept := settled_log finish; exact kept
      | _ => cases ok
  | resume | done | install =>
    cases outcome with
    | rejected => cases ok
    | fulfilled x =>
      cases x with
      | object | promise | testError => cases ok
      | scalar val =>
        cases val <;> first | cases ok | skip
        dsimp only [AsyncDispose.fire] at ok
        first
        | have kept := settled_log ok; exact kept
        | unfold AsyncDispose.forward at ok; have kept := subscribed_log ok; exact kept
        | obtain ⟨_,_,finish⟩ := unpack ok
          have kept := settled_log finish; exact kept

theorem history (run : Reactions.Runs (fifo p want) s js t) :
    t.extra.deliveries = s.extra.deliveries ++ js := by
  induction run with
  | idle => rw [List.append_nil]
  | next head handler _ ih =>
    obtain ⟨_,step⟩ := AsyncDelivery.unpack head handler
    rw [ih,handled step]
    change (_ ++ [_]) ++ _ = _
    rw [List.append_assoc]
    rfl

end JsProof.JSCert.Registered.Disposal

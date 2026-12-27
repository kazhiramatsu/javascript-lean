import Test262AsyncReturnedDispatch

/-!
An execution is an exact finite FIFO derivation with no fuel premise. The checker below obtains both success and refutation from this relation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncReturned
open PromiseMethod (Job Pair Segment)
open Async (bind_some)

theorem record_segment {s t : State} {cap : Pair} {v : Async.Value} {decision : Verdict}
    (h : s.record cap v decision = some t) : Segment s.world t.world := by
  unfold State.record at h
  let a := s.world.log (.handler cap.dest (.fulfilled v))
  let w := a.log (.argumentCount 1)
  have recorded := ((Segment.log s.world (.handler cap.dest (.fulfilled v)) rfl
    (fun _ => rfl)).trans (Segment.log a (.argumentCount 1) rfl (fun _ => rfl))).trans
      (verdict_segment w decision)
  change ((observe w decision).2.attempt cap (observe w decision).1 >>= _) = _ at h
  obtain ⟨_,step,h⟩ := bind_some h
  cases h
  exact recorded.trans (Segment.attempt step)

theorem action_segment {s t : State} {a : Action}
    (h : perform s a = some t) : Segment s.world t.world := by
  cases a with
  | call cap fn => exact call_segment (s := s) (cap := cap) (fn := fn) h
  | record cap v d => exact record_segment (s := s) (cap := cap) (v := v) (decision := d) h
  | native j =>
    rw [perform,State.apply] at h
    obtain ⟨_,step,h⟩ := bind_some h
    cases h
    exact Segment.job step

theorem job_segment {c : Client} {s t : State} {j : Job}
    (h : c.handle s j = some t) : Segment s.world t.world := by
  unfold Client.handle at h
  obtain ⟨_,_,step⟩ := bind_some h
  exact action_segment step

def Client.Execution (c : Client) (history : List Job) (after : State) : Prop :=
  ∃ first, c.seed.launch = some first ∧ Reactions.Runs c.engine first history after

theorem Client.unique {c : Client} {js ks : List Job} {s t : State}
    (left : c.Execution js s) (right : c.Execution ks t) : js = ks ∧ s = t := by
  obtain ⟨_,l,one⟩ := left
  obtain ⟨_,r,two⟩ := right
  cases Option.some.inj (l.symm.trans r)
  exact one.deterministic two

end JsProof.Test262.AsyncReturned

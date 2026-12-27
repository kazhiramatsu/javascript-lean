import Test262AsyncReturnedCall

/-!
Synchronous setup and both user callbacks are segments in the shared native-promise effect algebra. A fresh capability, an ignored return and an assertion failure all preserve its claim-counter invariant.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncReturned
open PromiseMethod (Job Pair Delta Segment)
open Async (bind_some)

theorem begin_segment {seed : Seed} {t : PromiseMethod.World} (h : seed.begin = some t) :
    Segment seed.initial t := by
  cases seed with
  | denied => exact (Segment.allocate _).trans (Segment.attempt h)
  | selected relay fn =>
    cases relay with
    | false => exact (Segment.allocate _).trans (Segment.attempt h)
    | true =>
      rw [Seed.begin] at h
      obtain ⟨_,inner,outer⟩ := bind_some h
      exact (Segment.allocate _).trans ((Segment.allocate _).trans
        ((Segment.attempt inner).trans (Segment.attempt outer)))

theorem launch_segment {seed : Seed} {t : State} (h : seed.launch = some t) :
    Segment seed.initial t.world := by
  unfold Seed.launch at h
  obtain ⟨_,start,h⟩ := bind_some h
  obtain ⟨⟨_,_⟩,subscribed,h⟩ := bind_some h
  cases h
  exact (begin_segment start).trans (Segment.chain subscribed)

theorem entered_segment (s : State) (cap : Pair) : Segment s.world (s.enter cap).world :=
  (Segment.log s.world (.handler cap.dest functionResult) rfl (fun _ => rfl)).trans
    (Segment.log _ (.argumentCount 1) rfl (fun _ => rfl))

theorem call_segment {s t : State} {cap : Pair} {fn : Closure}
    (h : s.call cap fn = some t) : Segment s.world t.world := by
  unfold State.call State.returnPromise at h
  obtain ⟨_,inner,h⟩ := bind_some h
  obtain ⟨_,resolved,h⟩ := bind_some h
  cases h
  exact (entered_segment s cap).trans ((Segment.allocate _).trans
    ((Segment.attempt inner).trans (Segment.attempt resolved)))

theorem verdict_segment (w : PromiseMethod.World) (verdict : Verdict) :
    Segment w (observe w verdict).2 := by
  cases verdict with
  | passed => exact (Segment.check w true).trans (Segment.check _ true)
  | badValue => exact (Segment.check w false).trans (Segment.object _)
  | badCount => exact (Segment.check w true).trans ((Segment.check _ false).trans (Segment.object _))

end JsProof.Test262.AsyncReturned

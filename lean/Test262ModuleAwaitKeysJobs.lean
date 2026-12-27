import Test262TlaLaws

/-!
A bare Number has no thenable behavior. Every literal key can suspend and
resume, for lists of arbitrary length. Keep the source text module's
execution capability distinct from every PromiseResolve allocation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.ModuleAwaitKeys
open ModuleAwait

def number (n : Nat) : V := .scalar (.number (.ofNat n))
def event (n : Nat) : Job := (.expression,.fulfilled (number n))
def result : Outcome := .fulfilled (.scalar .undef)

structure Ready (c : Clock) : Prop where
  idle : c.engine.queue = []
  tracked : c.engine.unhandled = []
  slot : c.engine.lookup 0 = some (.pending [.moduleDone])
  fresh : 0 < c.engine.fresh

theorem start_ready : ∃ c, beginModule = some c ∧ Ready c ∧ c.history = [] := by
  let s : Queue := {}
  let c : Clock := {engine := s.alloc.put 0 (.pending [.moduleDone])}
  exact ⟨c,rfl,⟨rfl,rfl,rfl,by decide⟩,rfl⟩

structure Awaited (c : Clock) (n : Nat) (after : Clock) : Prop where
  transition : wait c .expression (number n) = some (.fulfilled (number n),after)
  dispatch : ∃ stop, suspend c .expression (number n) = some stop ∧
    Delivered stop .expression (.fulfilled (number n)) after
  recorded : after.reverse = event n :: c.reverse
  grew : after.engine.fresh = c.engine.fresh + 1

theorem Ready.advance {c} (h : Ready c) (n : Nat) :
    ∃ after, Awaited c n after ∧ Ready after := by
  let r : Outcome := .fulfilled (number n)
  let issuedEngine := c.engine.alloc.notify c.engine.fresh [] r
  have idle : issuedEngine.queue = [] := by
    change c.engine.queue ++ [] = []
    rw [h.idle]
    rfl
  let s : Queue := {issuedEngine with
    queue := [event n], unhandled := issuedEngine.unhandled.erase c.engine.fresh}
  let stop := Clock.mk s c.reverse
  let after := Clock.mk {s with queue := []} (event n :: c.reverse)
  have hs : suspend c .expression (number n) = some stop := by
    unfold suspend
    rw [h.idle]
    change (issued c.engine r >>= fun p =>
      p.2.subscribe p.1 .expression >>= fun t => some (Clock.mk t c.reverse)) = some stop
    rw [issued_settled _ _ (by rfl)]
    change (issuedEngine.subscribe c.engine.fresh .expression >>=
      fun t => some (Clock.mk t c.reverse)) = some stop
    rw [Async.State.subscribe_settled (issued_lookup c.engine r)]
    change some (Clock.mk {issuedEngine with
      queue := issuedEngine.queue ++ [event n],
      unhandled := issuedEngine.unhandled.erase c.engine.fresh} c.reverse) = _
    rw [idle]
    rfl
  have hr : resume stop .expression = some (r,after) := resume_exact stop _ _ rfl
  have hw : wait c .expression (number n) = some (r,after) := by
    unfold wait
    rw [hs]
    exact hr
  refine ⟨after,⟨hw,⟨stop,hs,resumed hr⟩,rfl,rfl⟩,rfl,?_,?_,Nat.succ_pos _⟩
  · change c.engine.unhandled.erase c.engine.fresh = []
    rw [h.tracked]
    rfl
  · change issuedEngine.lookup 0 = _
    unfold issuedEngine
    rw [Async.State.notify_preserves _ _ _ _ _ (Nat.ne_of_gt h.fresh),
      Async.State.alloc_preserves _ _ h.fresh,h.slot]

inductive Suspensions : Clock → List Nat → Clock → Prop where
  | done : Suspensions c [] c
  | next : Awaited c n mid → Suspensions mid ns last → Suspensions c (n::ns) last

theorem Ready.all {c} (h : Ready c) (ns : List Nat) :
    ∃ last, Suspensions c ns last ∧ Ready last := by
  induction ns generalizing c with
  | nil => exact ⟨_,.done,h⟩
  | cons n ns ih =>
    obtain ⟨mid,step,ready⟩ := h.advance n
    obtain ⟨last,steps,ok⟩ := ih ready
    exact ⟨last,.next step steps,ok⟩

theorem Suspensions.exact {c ns last} (h : Suspensions c ns last) :
    last.history = c.history ++ ns.map event ∧
    last.engine.fresh = c.engine.fresh + ns.length := by
  induction h with
  | done => exact ⟨(List.append_nil _).symm,rfl⟩
  | next step _ ih =>
    unfold Clock.history at *
    rw [ih.1,ih.2,step.recorded,step.grew,List.reverse_cons,List.append_assoc,
      List.singleton_append,List.map_cons,List.length_cons,Nat.add_assoc,Nat.add_comm 1]
    exact ⟨rfl,rfl⟩

theorem Ready.finish {c} (h : Ready c) :
    ∃ last, complete c result = some (result,last) ∧ Completed c result last ∧
      clean last ∧ last.history = c.history ++ [(.moduleDone,result)] := by
  let s := c.engine.notify 0 [.moduleDone] result
  let stop := Clock.mk s c.reverse
  let last := Clock.mk {s with queue := []} ((Turn.moduleDone,result)::c.reverse)
  have q : s.queue = [(.moduleDone,result)] := by
    change c.engine.queue ++ [(.moduleDone,result)] = _
    rw [h.idle]
    rfl
  have hr : resume stop .moduleDone = some (result,last) := resume_exact stop _ _ q
  have ok : complete c result = some (result,last) := by
    unfold complete
    rw [h.idle,Async.State.settle_pending h.slot result rfl]
    change (resume stop .moduleDone >>= fun p =>
      guard p.2.engine.unhandled.isEmpty >>= fun _ => some p) = _
    rw [hr]
    change (guard c.engine.unhandled.isEmpty >>= fun _ => some (result,last)) = _
    rw [h.tracked]
    rfl
  have done := (completed ok).2
  exact ⟨last,ok,done,done.clean,List.reverse_cons⟩

theorem schedule (ns : List Nat) :
    ∃ c after last, beginModule = some c ∧ Suspensions c ns after ∧
      complete after result = some (result,last) ∧ Completed after result last ∧
      clean last ∧ last.history = ns.map event ++ [(.moduleDone,result)] := by
  obtain ⟨c,boot,ready,empty⟩ := start_ready
  obtain ⟨after,steps,h⟩ := ready.all ns
  obtain ⟨last,ok,done,idle,history⟩ := h.finish
  rw [steps.exact.1,empty,List.nil_append] at history
  exact ⟨c,after,last,boot,steps,ok,done,idle,history⟩

end JsProof.Test262.ModuleAwaitKeys

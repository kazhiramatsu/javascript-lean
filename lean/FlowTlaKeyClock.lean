import FlowTlaDelivery
import Test262ModuleAwaitKeysJobs
import FlowSeries

/-! The numeric key operand creates exactly one result slot. Its
fulfillment must deliver the number it was given, including when the
incoming heap was not reached from the ordinary module entry. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TlaKeyComposition
open ModuleAwaitKeys (number event result Awaited Suspensions)
open ModuleAwait (Clock)
open Flow (Runs)

def tick (n : Nat) : TlaComposition.Timed Unit :=
  (TlaComposition.wait .expression (number n)).bind fun _ => .done ()

theorem literal {c : Clock} (n : Nat) (idle : c.engine.queue = []) :
    ∃ after, Awaited c n after := by
  let r : ModuleAwait.Outcome := .fulfilled (number n)
  let sent := c.engine.alloc.notify c.engine.fresh [] r
  have empty : sent.queue = [] := by
    change c.engine.queue ++ [] = []
    rw [idle]; rfl
  let q : ModuleAwait.Queue := {sent with
    queue := [event n]
    unhandled := sent.unhandled.erase c.engine.fresh}
  let stop := Clock.mk q c.reverse
  have parked : ModuleAwait.suspend c .expression (number n) = some stop := by
    unfold ModuleAwait.suspend
    rw [idle]
    change (ModuleAwait.issued c.engine r >>= fun p =>
      p.2.subscribe p.1 .expression >>= fun t => some (Clock.mk t c.reverse)) = some stop
    rw [ModuleAwait.issued_settled _ _ rfl]
    change (sent.subscribe c.engine.fresh .expression >>= fun t => some (Clock.mk t c.reverse)) = _
    rw [Async.State.subscribe_settled (ModuleAwait.issued_lookup c.engine r)]
    change some (Clock.mk {sent with
      queue := sent.queue ++ [event n]
      unhandled := sent.unhandled.erase c.engine.fresh} c.reverse) = _
    rw [empty]; rfl
  let after := Clock.mk {q with queue := []} (event n :: c.reverse)
  have wake : ModuleAwait.resume stop .expression = some (r,after) :=
    ModuleAwait.resume_exact stop _ _ rfl
  exact ⟨after,by rw [ModuleAwait.wait,parked]; exact wake,
    ⟨stop,parked,ModuleAwait.resumed wake⟩,rfl,rfl⟩

variable {c t : Clock} {n : Nat} {ns ms : List Nat}

theorem tick_iff : Flow.Linear.effect (tick n) c = some ((),t) ↔ Awaited c n t := by
  rw [tick,Flow.Linear.sequence,TlaComposition.wait_eq]
  cases idle : c.engine.queue with
  | nil =>
    obtain ⟨after,done⟩ := literal n idle
    rw [done.transition]
    constructor
    · intro h; cases h; exact done
    · intro h
      cases Option.some.inj (h.transition.symm.trans done.transition)
      rfl
  | cons =>
    have no : ModuleAwait.wait c .expression (number n) = none := by
      rw [ModuleAwait.wait,ModuleAwait.suspend,idle]; rfl
    rw [no]
    exact ⟨(fun h => nomatch h),fun h => by rw [h.transition] at no; contradiction⟩

def Schedule (c : Clock) (ns : List Nat) (t : Clock) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (Flow.Series.compile tick ns) c)
    (Flow.VM.start (.done ()) t)

theorem schedule_iff : Schedule c ns t ↔ Suspensions c ns t := by
  induction ns generalizing c with
  | nil =>
    rw [Schedule,Flow.VM.execution_iff,Flow.Series.empty]
    constructor
    · rintro rfl; exact .done
    · intro h; cases h; rfl
  | cons x xs ih =>
    rw [Schedule,Flow.VM.execution_iff,Flow.Series.cons]
    constructor
    · rintro ⟨u,head,tail⟩
      exact .next (tick_iff.mp (Flow.Linear.runs_iff.mp head)) (ih.mp (Flow.VM.execution_iff.mpr tail))
    · intro h
      cases h with
      | next head tail =>
        exact ⟨_,Flow.Linear.runs_iff.mpr (tick_iff.mpr head),Flow.VM.execution_iff.mp (ih.mpr tail)⟩

theorem Schedule.exact (h : Schedule c ns t) :
    t.history = c.history ++ ns.map event ∧ t.engine.fresh = c.engine.fresh + ns.length :=
  (schedule_iff.mp h).exact

theorem append : Schedule c (ns ++ ms) t ↔ ∃ u, Schedule c ns u ∧ Schedule u ms t :=
  Flow.Series.trace_append

end JsProof.Test262.TlaKeyComposition

import JModelComputedHooks

/-!
The conversion trace singles out any computed element by its position,
including duplicate spellings. Class probes keep the post-state of a
getter, constructor or method when the next observation runs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ComputedObserve
open Test262 Test262.ComputedCoerce
open ComputedHooks (element element_iff)
open Flow.Linear (Code machine insist)
open AsyncWaitInput (guard_iff)
variable {keys : Keys} {frame : ComputedOrder.Frame}
    {s t : StatePair} {probe : ComputedOrder.Probe} {qs : List ComputedOrder.Probe}

theorem at_index {left right : List Entry} {second : Bool} {v}
    (run : Flow.Runs machine (Flow.Series.compile (element keys frame)
      (left ++ ⟨.computed second,v⟩ :: right)) s () t) :
    ∃ before after key e,
      Flow.Runs machine (Flow.Series.compile (element keys frame) left) s () before ∧
      Objects.Conversion.Exotic.FromObject ops 0 before.hooks (keys.id second) (some .string)
        (.normal (.primitive e.returned.datum),after.hooks) ∧
      Classes.WithComputed.keyOf e.returned = some key ∧
      e.receiver = keys.id second ∧ e.before = s.hooks.extra.count + count left ∧
      after.hooks.extra.history = e::before.hooks.extra.history ∧
      after.hooks.extra.count = before.hooks.extra.count+1 ∧
      frame.install before.object key v = some after.object ∧
      Flow.Runs machine (Flow.Series.compile (element keys frame) right) after () t := by
  obtain ⟨before,head,tail⟩ := Flow.Series.append.mp run
  obtain ⟨after,step,rest⟩ := Flow.Series.cons.mp tail
  obtain ⟨k,called,write⟩ := element_iff.mp step
  obtain ⟨e,effect,converted,recv,idx,history,one⟩ :=
    converted_once (second := second) called
  exact ⟨before,after,k,e,head,effect,converted,recv,idx.trans (ComputedHooks.count_exact head),
    history,one,write,rest⟩

def observe (frame : ComputedOrder.Frame) (p : ComputedOrder.Probe) :
    Code Classes.Store Unit :=
  (Flow.Plan.action (fun h => p.actual ⟨false,false⟩ frame h) "member access failed").bind
    fun actual => insist (decide (actual = p.expected)) (.done ())

variable {h k : Classes.Store}

theorem observe_iff : Flow.Runs machine (observe frame probe) h () k ↔
    probe.actual ⟨false,false⟩ frame h = some (probe.expected,k) := by
  rw [observe,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨result,u,ran,check⟩
    obtain ⟨same,done⟩ := guard_iff.mp check
    obtain ⟨_,rfl⟩ := Flow.Runs.done_iff.mp done
    cases of_decide_eq_true same
    exact Flow.Runs.action_iff.mp ran
  · intro ok
    exact ⟨_,_,Flow.Runs.action_iff.mpr ok,guard_iff.mpr ⟨decide_eq_true rfl,.done⟩⟩

theorem all_iff : Flow.Runs machine (Flow.Series.compile (observe frame) qs) h () k ↔
    ComputedOrder.Observed ⟨false,false⟩ frame h qs k := by
  induction qs generalizing h with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun eq => eq ▸ .done,fun run => by cases run; rfl⟩
  | cons a rest ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨u,one,more⟩
      exact .step (observe_iff.mp one) (ih.mp more)
    · intro run
      cases run with
      | step one more => exact ⟨_,observe_iff.mpr one,ih.mpr more⟩

end JsProof.JSCert.Registered.ComputedObserve

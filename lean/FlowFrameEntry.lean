import FlowFrameBody
import FlowCallbackReceiver
import FlowCallbackEffect
import Test262FrameOps

/-! Ordinary call entry binds this, allocates a distinct arguments
object, and records the call. A return suppresses later body statements.
An implicit return passes undefined to the array method. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.FrameComposition
open FrameScripts hiding Flow Runs
open Flow.Linear (Code effect sequence fetch insist require lookup_eq continue_eq)
open Objects.ArrayCallback (Invocation Event boolean truth)
open Flow.Linear (ask ask_eq)

def beginCall (strict : Bool) (call : Objects.ArrayCallback.Invocation) : Code Realm Entry :=
  (Flow.CallbackReceiver.bind box global strict call.thisArg).bind fun receiver =>
    .read fun t =>
      let (i,next) := arguments t call.args
      let e := Entry.mk call receiver i
      .write next (.write (note next e) (.done e))

theorem beginCall_eq (strict : Bool) (h : Realm) (call : Objects.ArrayCallback.Invocation) :
    effect (beginCall strict call) h = FrameScripts.enter strict h call := by
  rw [beginCall,sequence,Flow.CallbackReceiver.bind_eq,FrameScripts.enter]
  apply continue_eq; rintro ⟨v,t⟩; rfl

theorem beginCall_iff {strict : Bool} {h t : Realm} {call : Objects.ArrayCallback.Invocation} {e : Entry} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (beginCall strict call) h)
      (Flow.VM.start (.done e) t) ↔ Enters strict h call e t := by
  rw [Flow.Linear.trace_iff,beginCall_eq,FrameScripts.enter_iff]

def run (strict : Bool) : Flow.Callback.Entry.Body FrameScripts.State Closure :=
  fun fn call => (beginCall strict call).bind fun e =>
    (body ⟨fn.body.params,e⟩ fn.body.code).bind fun flow => .done (.normal (flow.getD .undef))

theorem run_eq (strict : Bool) (fn : Closure) (call : Objects.ArrayCallback.Invocation) (h : Realm) :
    effect (run strict fn call) h = FrameScripts.apply strict fn.body h call := by
  rw [run,sequence,beginCall_eq,FrameScripts.apply]
  apply continue_eq; rintro ⟨e,t⟩
  rw [sequence,body_eq]
  apply continue_eq; rintro ⟨out,z⟩; rfl

theorem implemented (strict : Bool) (fn : Closure) :
    Flow.Callback.Entry.Implements (run strict) fn (ops strict fn) :=
  run_eq strict fn

variable {strict : Bool} {fn : Closure} {h t : Realm} {call : Objects.ArrayCallback.Invocation} {v : Objects.Completion V}

theorem run_iff :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (run strict fn call) h)
      (Flow.VM.start (.done v) t) ↔ Applied strict fn.body h call (v,t) := by
  rw [Flow.Linear.trace_iff,run_eq,apply_iff]

theorem entry_iff (log : List Event) :
    Flow.Runs (Flow.Callback.Entry.machine (run strict)) (.send (fn,call))
      ⟨h,log⟩ (Flow.Observation.exit id v) ⟨t,log⟩ ↔
    Applied strict fn.body h call (v,t) := by
  rw [Flow.Callback.Entry.entry_iff]
  constructor
  · rintro ⟨out,ran,eq,_⟩
    cases Flow.Observation.same_exit eq
    exact run_iff.mp (Flow.Linear.trace_iff.mpr ran)
  · intro ok
    exact ⟨v,Flow.Linear.trace_iff.mp (run_iff.mpr ok),rfl,rfl⟩

theorem logged {log next : List Event}
    (ran : Flow.Runs (Flow.Callback.Entry.machine (run strict)) (.send (fn,call))
      ⟨h,log⟩ (Flow.Observation.exit id v) ⟨t,next⟩) :
    next = log ∧ ∃ e u, Enters strict h call e u ∧
      history t = (e :: h.extra.entered,e.arguments :: h.extra.arguments) := by
  have eq : log = next := by
    obtain ⟨_,_,_,same⟩ := Flow.Callback.Entry.entry_iff.mp ran
    exact same
  subst next
  exact ⟨rfl,((entry_iff log).mp ran).logged⟩

end JsProof.Test262.FrameComposition

import FlowClassInheritedResolve
import FlowClassEditEmbed
import FlowCallbackStatements

/-! Select the method before argument evaluation. Invocation keeps
    the intermediate heap, the exact exit and the caller's prior log. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.InheritedScripts.InheritFlow
open Objects CallbackScripts
open Flow (Runs)
open Flow.Linear (effect sequence emit insist fetch)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (allow found given receiving changed)
open Flow.Linear.Commands (receipt)
open Flow.Callback.Profile (machine Accounts Performs bounded)
open Flow.Callback.Profile.LinearStore (wrap framed)
open Objects.ArrayCallback (Event Trail Executes)

abbrev Job := CallbackComposition.Program
abbrev Log := List Event
abbrev runtime (fs : Table) := machine (CallbackScripts.ops fs)

def call (fs : Table) (d : Dispatch) : Job (Objects.Completion V) :=
  (wrap (request d)).bind fun r => bounded (CallbackScripts.ops fs) r SearchScripts.budget

variable {fs : Table} {h t : Realm} {d : Dispatch} {c : Objects.Completion V}
  {log seen : Log}

theorem request_exact (d : Dispatch) :
    Accounts (CallbackScripts.ops fs) h (wrap (request d)) (d.request h) := by
  intro log r t
  constructor
  · rintro ⟨_,ran⟩
    exact (request_effect d h).symm.trans (framed.mp ran).1
  · intro hit
    exact ⟨_,framed.mpr ⟨(request_effect d h).trans hit,rfl⟩⟩

theorem call_exact (d : Dispatch) :
    Accounts (CallbackScripts.ops fs) h (call fs d) (d.eval fs h) := by
  rw [call,Dispatch.eval]
  exact (request_exact d).bind fun _ _ => Accounts.bounded _ _ _ _

def Invocation (fs : Table) (h : Realm) (log : Log) (d : Dispatch)
    (c : Objects.Completion V) (t : Realm) (seen : Log) : Prop :=
  Flow.VM.Trace (runtime fs).expand (Flow.VM.start (call fs d) ⟨h,log⟩)
    (Flow.VM.start (.done c) ⟨t,seen⟩)

theorem dispatched :
    (∃ events, Invocation fs h log d c t events) ↔ Dispatched fs h d (c,t) := by
  rw [← dispatch_iff,← call_exact d log c t]
  exact ⟨fun ⟨ev,p⟩ => ⟨ev,Flow.VM.execution_iff.mp p⟩,
    fun ⟨ev,p⟩ => ⟨ev,Flow.VM.execution_iff.mpr p⟩⟩

theorem trace_iff : Invocation fs h log d c t seen ↔
    ∃ r start tr, d.request h = some (r,start) ∧
      Executes (CallbackScripts.ops fs) start r tr ∧ tr.events.length ≤ SearchScripts.budget ∧
      c = tr.result ∧ t = tr.heap ∧ seen = tr.events.reverse ++ log := by
  rw [Invocation,Flow.VM.execution_iff,call,Runs.bind_iff]
  constructor
  · rintro ⟨r,⟨start,prev⟩,head,tail⟩
    obtain ⟨req,rfl⟩ := framed.mp head
    obtain ⟨tr,ran,rfl,eq⟩ := Flow.Callback.Profile.bounded_iff.mp tail
    cases eq
    obtain ⟨exec,limit⟩ := Objects.ArrayCallback.run_iff.mp ran
    exact ⟨_,_,_,(request_effect d h).symm.trans req,exec,limit,rfl,rfl,rfl⟩
  · rintro ⟨r,start,tr,req,exec,limit,rfl,rfl,rfl⟩
    exact ⟨r,⟨start,log⟩,framed.mpr ⟨(request_effect d h).trans req,rfl⟩,
      Flow.Callback.Profile.bounded_iff.mpr ⟨tr,
        Objects.ArrayCallback.run_iff.mpr ⟨exec,limit⟩,rfl,rfl⟩⟩

end JsProof.Test262.InheritedScripts.InheritFlow

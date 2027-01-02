import FlowClassRegExpCallbackRun

/-! One machine trace covers creation, dispatch, replacement callbacks,
    conversion and final observation. The observer uses the post-call heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCallback.CallbackFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine)
open Flow.PatternProtocol (Methods Models)
open Flow.Effect (Implements)
open Flow.OrdinaryAccess (Dispatches)
open StringScripts (State World proto)
open StringScripts.StringFlow (V Code OutcomeCode fire fires)
open RegExpProtocol.ProtocolFlow (observe observe_iff matcher matcher_models)
open RegExpMatch.AccessFlow (path_effect resolves)
open RegExpResult.ResultFlow (Build heap boot setupPlan create_iff)
open RegExpCursor.CursorFlow (literalFields record_effect)

def code (p : Program) : Build Unit :=
  (preparePlan p.site).bind fun c =>
    heap.embed ((invokePlan c p.body p.subject).bind (observe p.expected))

def Trace (p : Program) (t : World) : Prop :=
  ∃ x, Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (code p) boot)
    (Flow.VM.start (.done ()) x) ∧ x.heap = t

theorem trace_iff {p t} : Trace p t ↔
    ∃ c h out, Prepared p.site c h ∧ Invoked c (action p.body) h p.subject out ∧
      RegExpProtocol.Observed p.expected out t := by
  constructor
  · rintro ⟨x,exec,rfl⟩
    obtain ⟨z,y,built,run⟩ := Runs.bind_iff.mp (Flow.VM.execution_iff.mp exec)
    obtain ⟨_,call,rfl⟩ := heap.frame.mp run
    obtain ⟨_,_,ran,seen⟩ := Runs.bind_iff.mp call
    exact ⟨_,_,_,prepared_iff.mp ⟨z,y,built,rfl,rfl⟩,invoke_iff.mp ran,observe_iff.mp seen⟩
  rintro ⟨c,h,⟨out,u⟩,ready,invoked,seen⟩
  obtain ⟨z,y,built,rfl,rfl⟩ := prepared_iff.mpr ready
  exact ⟨y.withHeap t,Flow.VM.execution_iff.mpr (.bind built (heap.frame.mpr
    ⟨_,.bind (invoke_iff.mpr invoked) (observe_iff.mpr seen),rfl⟩)),rfl⟩

def Complete (p : Program) : Prop := ∃ t, Trace p t

theorem complete_iff {p} : Complete p ↔ Verified p := by
  constructor
  · rintro ⟨t,exec⟩
    obtain ⟨c,h,out,a,b,e⟩ := trace_iff.mp exec
    exact ⟨c,h,out,t,a,b,e⟩
  rintro ⟨c,h,out,t,a,b,e⟩
  exact ⟨t,trace_iff.mpr ⟨c,h,out,a,b,e⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ RegExpCallback.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.RegExpCallback.CallbackFlow

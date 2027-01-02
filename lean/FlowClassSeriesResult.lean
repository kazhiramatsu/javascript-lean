import FlowClassSeriesObserve

/-! Link closure creation and all later effects by one VM trace, retaining the last heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpSeries.SeriesFlow
open Objects
open RegExpProtocol.ProtocolFlow (matcher matcher_models observe_iff)
open Values (Text Datum)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (World State proto)
open StringScripts.StringFlow (Code V OutcomeCode fire fires allocate)
open RegExpClosures (localVar write read_back)
open RegExpResult (Frame start closure)
open RegExpResult.ResultFlow (Build boot heap env field field_effect object object_effect object_iff
  create_iff assign_iff load_effect)
open RegExpArray.ArrayFlow (create create_effect)
open RegExpIterator (functionPrototype)
open StringCast.CastFlow (loadPlan loadPlan_iff)
open RegExpMatch.AccessFlow (path_effect resolves assign assign_effect assigned)
open StringMatchIterator (builtinExec)
open RegExpExec (lastKey execKey)
variable {h t : World} {c : Context} {p : Program} {plan : Plan}
  {name : String} {pat : RegExpSyntax.Literal} {rule : Rule} {r : Frame}

def program (p : Program) : Build Unit :=
  (launch p.pattern p.name p.plan).bind fun c =>
    heap.embed ((attempt c p.probe).bind fun _ => post c p.post)

def Trace (p : Program) (t : World) : Prop :=
  ∃ x, Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (program p) boot)
    (Flow.VM.start (.done ()) x) ∧ x.heap = t

theorem trace_iff : Trace p t ↔
    ∃ c h, Ready p.pattern p.name p.plan c h ∧ Request c p.probe h t ∧ Seen c t p.post := by
  constructor
  · rintro ⟨x,run,rfl⟩
    obtain ⟨c,y,build,tail⟩ := Runs.bind_iff.mp (Flow.VM.execution_iff.mp run)
    obtain ⟨t,rest,rfl⟩ := heap.frame.mp tail
    obtain ⟨_,u,request,last⟩ := Runs.bind_iff.mp rest
    obtain ⟨seen,rfl⟩ := post_iff.mp last
    exact ⟨c,y.heap,launch_iff.mp ⟨y,build,rfl⟩,attempt_iff.mp request,seen⟩
  rintro ⟨c,_,ready,request,seen⟩
  obtain ⟨y,setup,rfl⟩ := launch_iff.mpr ready
  refine ⟨y.withHeap t,Flow.VM.execution_iff.mpr (Runs.bind_iff.mpr
    ⟨_,_,setup,heap.frame.mpr ⟨_,?_,rfl⟩⟩),rfl⟩
  exact Runs.bind_iff.mpr ⟨(),t,attempt_iff.mpr request,post_iff.mpr ⟨seen,rfl⟩⟩

def Complete (p : Program) := ∃ t, Trace p t

theorem complete_iff : Complete p ↔ Verified p := by
  constructor
  · rintro ⟨t,run⟩
    obtain ⟨c,h,ready,⟨found,out,step,observed⟩,seen⟩ := trace_iff.mp run
    exact ⟨c,h,out,t,ready,found,fun _ _ _ hit => callback hit,step,observed,seen⟩
  rintro ⟨c,h,out,t,ready,found,_,step,observed,seen⟩
  exact ⟨t,trace_iff.mpr ⟨c,h,ready,⟨found,out,step,observed⟩,seen⟩⟩

end JsProof.Test262.RegExpSeries.SeriesFlow

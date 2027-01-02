import FlowClassRegExpResultCall

/-! All probes see the same custom exec closure and its captured result. Each protocol call starts in the heap produced by the preceding assertion. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpResult.ResultFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open StringScripts (World State getter proto)
open StringScripts.StringFlow (Code V OutcomeCode fire fires allocate raise)
open StringCast.CastFlow (loadPlan loadPlan_iff)
open RegExpMatch.AccessFlow (path_effect resolves assign assign_effect assigned)
open RegExpProtocol.ProtocolFlow (matcher matcher_models observe observe_iff)
open RegExpArray.ArrayFlow (create create_effect)
open RegExpIterator (functionPrototype)

def command (c : Context) (p : Probe) : Code Unit :=
  (RegExpMatch.AccessFlow.path (path c)).bind fun _ =>
    (replace c p).bind (observe p.expected)

theorem command_iff {c p h t} : Runs machine (command c p) h () t ↔ Step c h p t := by
  rw [command,Runs.bind_iff]
  constructor
  · rintro ⟨_,u,resolved,rest⟩
    obtain ⟨found,same⟩ := (path_effect _ _).run.mp resolved
    subst u
    obtain ⟨_,_,replaced,seen⟩ := Runs.bind_iff.mp rest
    exact ⟨resolves.mp found,_,replace_iff.mp replaced,observe_iff.mp seen⟩
  rintro ⟨found,⟨result,u⟩,replaced,seen⟩
  exact ⟨_,_,(path_effect _ _).run.mpr ⟨resolves.mpr found,rfl⟩,
    Runs.bind_iff.mpr ⟨result,u,replace_iff.mpr replaced,observe_iff.mpr seen⟩⟩

theorem script_iff {c h xs t} :
    Runs machine (Flow.Series.compile (command c) xs) h () t ↔ Script c h xs t := by
  induction xs generalizing h with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun eq => by cases eq; exact .nil,fun all => by cases all; rfl⟩
  | cons x xs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨_,one,tail⟩; exact .cons (command_iff.mp one) (ih.mp tail)
    intro all
    cases all with
    | cons one tail => exact ⟨_,command_iff.mpr one,ih.mpr tail⟩

def scriptPlan (p : Program) : Build Unit :=
  (setupPlan p.pattern p.fields).bind fun c =>
    heap.embed (Flow.Series.compile (command c) p.probes)

theorem script_final {p t} :
    (∃ x, Runs machine (scriptPlan p) boot () x ∧ x.heap = t) ↔
      ∃ c h, Ready p.pattern p.fields c h ∧ Script c h p.probes t := by
  constructor
  · rintro ⟨x,ran,rfl⟩
    obtain ⟨c,y,setup,run⟩ := Runs.bind_iff.mp ran
    obtain ⟨_,steps,rfl⟩ := heap.frame.mp run
    exact ⟨c,y.heap,prepared.mp ⟨y,setup,rfl⟩,script_iff.mp steps⟩
  rintro ⟨c,_,ready,steps⟩
  obtain ⟨y,setup,rfl⟩ := prepared.mpr ready
  exact ⟨y.withHeap t,Runs.bind_iff.mpr
    ⟨_,_,setup,heap.frame.mpr ⟨_,script_iff.mpr steps,rfl⟩⟩,rfl⟩

def Complete (p : Program) : Prop :=
  selected p = true ∧ ∃ x, Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (scriptPlan p) boot) (Flow.VM.start (.done ()) x)

theorem complete_iff {p} : Complete p ↔ Verified p := by
  constructor
  · rintro ⟨ok,x,exec⟩
    obtain ⟨c,h,ready,steps⟩ := script_final.mp ⟨x,Flow.VM.execution_iff.mp exec,rfl⟩
    exact ⟨ok,c,h,x.heap,ready,steps⟩
  rintro ⟨ok,c,h,t,ready,steps⟩
  obtain ⟨x,run,_⟩ := script_final.mpr ⟨c,h,ready,steps⟩
  exact ⟨ok,x,Flow.VM.execution_iff.mpr run⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ RegExpResult.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.RegExpResult.ResultFlow

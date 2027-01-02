import FlowClassRegExpHierarchyCall

/-! Share the post-construction heap across all probes. Program decoding
    and the final assertion refer to one complete VM execution. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpHierarchy.HierarchyFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine expectTrue Confirms)
open StringScripts (World getter)
open StringScripts.StringFlow (Code fire fires)
open RegExpMatch.AccessFlow (checked check_effect path_effect resolves assign assign_effect assigned)
open RegExpKind (Family)
open StringFlags (prototype)
open RegExpContext.ContextFlow (Plan heapCell)
open StringFlags (Realm)
open RegExpModifier.ModifierFlow (createPlan create_iff)
open RegExpKind.KindFlow (inspectPlan inspect_iff trace_iff)

def via (qs : List RegExpKind.Query) : Plan Unit :=
  (runWith aliasPath).bind fun _ =>
    withReceiver .result (Flow.Series.compile (inspectPlan sample) qs)

theorem via_iff {qs} : (∃ u, Runs machine (via qs) initial () u) ↔
    Verified (.viaConstructor qs) := by
  constructor
  · rintro ⟨_,ran⟩
    obtain ⟨_,_,read,after⟩ := Runs.bind_iff.mp ran
    obtain ⟨_,hit,rfl⟩ := heapCell.frame.mp read
    cases alias_iff.mp hit
    obtain ⟨_,exec⟩ := with_receiver.mp ⟨_,after⟩
    exact .constructed installed created (trace_iff.mp (Flow.VM.execution_iff.mpr exec)).1
  intro ok
  cases ok with | constructed _ _ observed =>
  obtain ⟨t,more⟩ := (with_receiver (ref := .result)
    (f := Flow.Series.compile (inspectPlan sample) qs)).mpr
    ⟨sample.heap,Flow.VM.execution_iff.mp (trace_iff.mpr ⟨observed,rfl⟩)⟩
  exact ⟨t,.bind (heapCell.frame.mpr ⟨_,alias_iff.mpr rfl,rfl⟩) more⟩

def compile : Program → Plan Unit
  | .inheritValue p => withReceiver p.source (probe p)
  | .viaConstructor qs => via qs
  | .isPrototype f b => runWith (instancePlan f b)
  | .protoTag s => runWith (protoTag s)
  | .instanceTag s => withReceiver .result (instanceTag s)
  | .exec s => runWith (failure s)

def Complete (p : Program) :=
  ∃ t, Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (compile p) initial) (Flow.VM.start (.done ()) t)

theorem runs {p} : Complete p ↔ ∃ t, Runs machine (compile p) initial () t :=
  ⟨fun ⟨_,ran⟩ => ⟨_,Flow.VM.execution_iff.mp ran⟩,
    fun ⟨_,ran⟩ => ⟨_,Flow.VM.execution_iff.mpr ran⟩⟩

theorem complete_iff {p} : Complete p ↔ Verified p := by
  rw [runs]
  cases p with
  | inheritValue p =>
    rw [compile,with_receiver]
    constructor
    · exact fun ⟨_,hit⟩ => .inherited (probe_iff.mp hit)
    intro yes
    cases yes with | inherited d => exact ⟨_,probe_iff.mpr d⟩
  | viaConstructor => exact via_iff
  | isPrototype =>
    rw [compile,run_with]
    constructor
    · exact fun ⟨_,hit⟩ => .lineage installed (instance_iff.mp hit).1
    intro yes
    cases yes with | lineage _ d => exact ⟨_,instance_iff.mpr ⟨d,rfl⟩⟩
  | protoTag => exact run_with.trans proto_tag
  | instanceTag s => exact (with_receiver (ref := .result) (f := instanceTag s)).trans instance_tag
  | exec => exact run_with.trans failure_iff

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpUnicodeScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ RegExpHierarchy.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.RegExpHierarchy.HierarchyFlow

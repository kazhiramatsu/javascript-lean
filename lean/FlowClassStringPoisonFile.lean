import FlowClassStringPoisonTrace

/-! Verify the last protected binding and the exact counter assertion
    after running the entire script. These are real reads in the trace. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringPoison.PoisonFlow
open Objects
open Values (Text)
open Flow.Linear (effect sequence machine fetch expectTrue Confirms)
open StringScripts (State World Expected proto)
open StringScripts.StringFlow (Code OutcomeCode V allocate)
open StringFlags.FlagFlow (definePlan define_plan_iff allocation expect expect_iff)
open RegExpClosures.ClosureFlow (fetch_iff)

def scriptPlan (p : Program) : ProgramCode Unit :=
  (expectTrue (p.commands.any tested)).bind fun _ =>
  (Flow.Series.compile row p.commands).bind fun _ =>
    watch.bind fun _ => .read fun t =>
      expectTrue (decide (t.heap.extra.count "poisoned" = p.expected))

def Complete (p : Program) : Prop :=
  ∃ t, Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (scriptPlan p) {}) (Flow.VM.start (.done ()) t)

theorem complete_iff {p} : Complete p ↔ Verified p := by
  constructor
  · rintro ⟨t,trace⟩
    obtain ⟨_,_,required,rest⟩ := Flow.Runs.bind_iff.mp (Flow.VM.execution_iff.mp trace)
    obtain ⟨test,rfl⟩ := (Confirms.test ..).run.mp required
    obtain ⟨_,u,ran,final⟩ := Flow.Runs.bind_iff.mp rest
    obtain ⟨_,_,seen,endRun⟩ := Flow.Runs.bind_iff.mp final
    obtain ⟨safe,rfl⟩ := watch_iff.mp seen
    rw [Flow.Runs.read_iff] at endRun
    obtain ⟨eq,rfl⟩ := (Confirms.test ..).run.mp endRun
    exact ⟨StringEdition.listed _,test,_,trace_iff.mp (Flow.VM.execution_iff.mpr ran),
      safe,of_decide_eq_true eq⟩
  rintro ⟨_,test,t,ran,safe,eq⟩
  exact ⟨t,Flow.VM.execution_iff.mpr (.bind ((Confirms.test ..).run.mpr ⟨test,rfl⟩)
    (.bind (Flow.VM.execution_iff.mp (trace_iff.mpr ran))
      (.bind (watch_iff.mpr ⟨safe,rfl⟩)
        (Flow.Runs.read_iff.mpr ((Confirms.test ..).run.mpr ⟨decide_eq_true eq,rfl⟩)))))⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (StringFlagsScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ StringPoison.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.StringPoison.PoisonFlow

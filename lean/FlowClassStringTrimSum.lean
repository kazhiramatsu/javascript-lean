import FlowClassStringPlusChain
import FlowClassStringTrimExamine
import Test262StringTrimJoin

/-! The second expression sees the first string and the heap it left behind. Resolve trim on the actual primitive result before comparison. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringTrimJoin.SumFlow
open Objects
open Objects.Strings
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine effect sequence expectTrue Confirms insist insisting)
open StringScripts (World State getter)
open StringScripts.StringFlow (Code V OutcomeCode fire fires)
open StringMethodLoan.LoanFlow (resolve resolve_iff)
open StringPlus.AddFlow (link_iff chainPlan eval_iff)
open StringTrim (initial trim)
open StringTrim.TrimFlow (compare_iff examine_iff)

def program (p : Program) : Code Unit :=
  (chainPlan none p.original.head p.original.rest).bind fun s =>
  (chainPlan (some s) p.padded.head p.padded.rest).bind fun output =>
  (resolve trim (.primitive (.text output))).bind fun _ =>
    StringTrim.TrimFlow.compare (.primitive (.text output)) s

def Trace (p : Program) (w : World) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (program p) initial)
    (Flow.VM.start (.done ()) w)

theorem trace_iff {p w} :
    Trace p w ↔ ∃ s h output t u,
      StringPlus.Linked none initial p.original.head p.original.rest s h ∧
      StringPlus.Linked (some s) h p.padded.head p.padded.rest output t ∧
      StringMethodLoan.Resolved trim t (.primitive (.text output)) u ∧
      StringTrim.Trimmed StringCalls.ops u (.primitive (.text output)) s w := by
  rw [Trace,Flow.VM.execution_iff,program,Runs.bind_iff]
  constructor
  · rintro ⟨s,h,head,rest⟩
    obtain ⟨output,t,sum,tail⟩ := Runs.bind_iff.mp rest
    obtain ⟨_,u,read,last⟩ := Runs.bind_iff.mp tail
    exact ⟨s,h,output,t,u,link_iff.mp head,link_iff.mp sum,resolve_iff.mp read,compare_iff.mp last⟩
  rintro ⟨s,h,output,t,u,head,sum,read,last⟩
  exact ⟨s,h,link_iff.mpr head,.bind (link_iff.mpr sum)
    (.bind (resolve_iff.mpr read) (compare_iff.mpr last))⟩

theorem exact_trace {p w} : Trace p w ↔ execute p = some w := by
  rw [Trace,Flow.VM.execution_iff,program,Runs.bind_iff,execute]
  constructor
  · rintro ⟨s,h,head,rest⟩
    obtain ⟨output,t,sum,tail⟩ := Runs.bind_iff.mp rest
    obtain ⟨_,u,read,last⟩ := Runs.bind_iff.mp tail
    exact Assign.bind_some_iff.mpr ⟨(s,h),eval_iff.mp head,Assign.bind_some_iff.mpr
      ⟨(output,t),eval_iff.mp sum,Assign.bind_some_iff.mpr
        ⟨u,RegExpActions.AdvanceFlow.located.mpr (resolve_iff.mp read),
          examine_iff.mpr (compare_iff.mp last)⟩⟩⟩
  intro ok
  obtain ⟨⟨s,h⟩,head,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨output,t⟩,sum,tail⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨u,read,last⟩ := Assign.bind_some_iff.mp tail
  exact ⟨s,h,eval_iff.mpr head,.bind (eval_iff.mpr sum)
    (.bind (resolve_iff.mpr (StringTrim.located read)) (compare_iff.mpr (StringTrim.examined last)))⟩

end JsProof.Test262.StringTrimJoin.SumFlow

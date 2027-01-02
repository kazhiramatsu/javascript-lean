import FlowArrayFromBuildObserve

/-! Thread the exact intermediate heap into the assertion plan. Keep
the source's helper choice in both the two-mode file rule and its inverse. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorBuildComposition
open Flow.Linear (Code effect machine fetch insist require sequence)
open Flow (Runs)
open Objects (ObjectId Key)
open Objects.Iteration
open Objects.Assign (indexKey lengthKey)
open IteratorBuild
open GeneratorMeta (V key)
variable {p : IteratorBuild.Program} {h t : Memory} {i : ObjectId} {v : V}

open Flow.Linear (isolate isolate_iff)


def execute (p : IteratorBuild.Program) : Code Unit Memory :=
  (isolate (initial p) (build p)).bind fun out => report out.2 out.1 p

theorem execute_iff : Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (execute p) ()) (Flow.VM.start (.done t) ()) ↔ Complete t p := by
  rw [Flow.VM.execution_iff,execute,Runs.bind_iff,Complete]
  constructor
  · rintro ⟨⟨id,mid⟩,⟨⟩,start,rest⟩
    obtain ⟨hit,built⟩ := build_iff.mp (isolate_iff.mp start).1
    rw [← Flow.VM.execution_iff,Flow.Linear.Query.trace,report_eq] at rest
    exact ⟨id,mid,hit,built,rest⟩
  · rintro ⟨id,mid,hit,built,seen⟩
    refine ⟨(id,mid),(),isolate_iff.mpr ⟨build_iff.mpr ⟨hit,built⟩,rfl⟩,?_⟩
    rw [← Flow.VM.execution_iff,Flow.Linear.Query.trace,report_eq]
    exact seen

def Pass (helpers strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    p.helper = helpers ∧ ∃ t, Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (execute p) ()) (Flow.VM.start (.done t) ())

theorem pass_iff {helpers strict : Bool} {effective : String} :
    Pass helpers strict effective ↔ IteratorBuild.Pass helpers strict effective :=
  ⟨fun ⟨ts,p,l,r,h,t,ran⟩ => ⟨ts,p,l,r,h,t,execute_iff.mp ran⟩,
    fun ⟨ts,p,l,r,h,t,ran⟩ => ⟨ts,p,l,r,h,t,execute_iff.mpr ran⟩⟩

theorem passBoth {helpers : Bool} {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.accept helpers = true) (mode : Bool) : Pass helpers mode (script mode src) :=
  pass_iff.mpr (IteratorBuild.passBoth bind comment lex read checked mode)

end JsProof.Test262.IteratorBuildComposition

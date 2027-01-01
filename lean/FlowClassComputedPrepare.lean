import FlowClassComputedConstruct
import Test262Computed

set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.ComputedFlow
open Values Objects WithComputed
open Flow (Plan Runs)
open ClassFlow (Dispatch Reply ProgramStep)

def prepare (p : WithComputed.Program) : ScriptStep Unit :=
  (create p.subject).bind fun q =>
  (members q p.items).bind fun y =>
  finish y p.subject

variable {p : WithComputed.Program} {t : State}

theorem prepare_iff :
    Runs machine (prepare p) (initial p.global) () t ↔ Prepared p t := by
  rw [prepare,Runs.bind_iff]
  constructor
  · rintro ⟨q,s,created,rest⟩
    obtain ⟨y,u,collected,finished⟩ := Runs.bind_iff.mp rest
    obtain ⟨endHeap,same⟩ := finish_iff.mp finished
    have layout := members_iff.mp collected
    have beginning := create_iff.mp created
    obtain ⟨keys,trace⟩ := source_order layout
    have first : s.global = p.global := by
      have result := congrArg (Option.map Stage.global) beginning
      cases eq : p.subject with
      | object => rw [eq] at result; exact (Option.some.inj result).symm
      | classType =>
        rw [eq,start] at result
        cases link : links Classes.empty none with
        | none => rw [link] at result; cases result
        | some pair => rw [link] at result; exact (Option.some.inj result).symm
    refine ⟨_,_,keys,beginning,layout,?_,same.symm,endHeap⟩
    rw [← first,← same]
    exact trace
  · rintro ⟨first,stage,_,beginning,layout,_,same,endHeap⟩
    exact ⟨Queue.ofStage first,world first,create_iff.mpr beginning,Runs.bind_iff.mpr
      ⟨Queue.ofStage stage,world stage,members_iff.mpr layout,finish_iff.mpr ⟨endHeap,same.symm⟩⟩⟩

theorem prepared :
    Flow.VM.Trace expand (Flow.VM.start (prepare p) (initial p.global))
      (Flow.VM.start (.done ()) t) ↔ p.prepare = some t :=
  Flow.VM.execution_iff.trans (prepare_iff.trans WithComputed.prepared_iff.symm)

end JsProof.Test262.Classes.ComputedFlow

import FlowClassRegExpGeneratorFields

/-! With ordinary allocation the iterator returns exactly the
    checker result, including its identity, phase and complete heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpActions.AdvanceFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence Confirms expectTrue)
open Flow.ResultAllocation (Padding make exact_iff created_iff)
open RegExpExec (Request Phase)
open StringScripts (State World getter)
open StringScripts.StringFlow (Code V fire fires)
open StringMethodLoan.LoanFlow (resolve resolve_iff)
variable {op : RegExpExec.Ops State} {m : Flow.PatternProtocol.Methods State Empty Empty}
  {i : ObjectId} {q : Request} {phase : Phase} {h t : World} {r : Reply} {pad : Padding}

def result (op : RegExpExec.Ops State) (i : ObjectId) (q : Request)
    (phase : Phase) (h : World) : Option Reply := do
  let t ← StringTrim.locate advanceSite h (.object i)
  let (.normal o,u) ← RegExpExec.request op q t phase | none
  let (j,w) := IteratorResult.create u 0 (value o) o.isNone
  return ⟨o,RegExpExec.continuation q (.normal o),j,w⟩

theorem result_iff (ok : Flow.PatternProtocol.Models machine m op)
    (write : Flow.OrdinaryAccess.Dispatches machine fire op.setter) :
    Runs machine (resume m op i q phase {}) h r t ↔
      result op i q phase h = some r ∧ t = r.heap := by
  constructor
  · intro ran
    obtain ⟨rfl,phaseAt,u,call,made⟩ := resume_iff.mp ran
    obtain ⟨w,lookup,exec⟩ := (enter_iff ok write).mp call
    refine ⟨?_,rfl⟩
    rw [result,located.mpr lookup]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [RegExpExec.request_iff.mpr exec]
    dsimp only [Option.bind_some]
    rw [exact_iff.mp made,← phaseAt]
    rfl
  rintro ⟨valid,rfl⟩
  obtain ⟨w,look,rest⟩ := Assign.bind_some_iff.mp valid
  obtain ⟨⟨out,u⟩,call,last⟩ := Assign.bind_some_iff.mp rest
  cases out with
  | typeError | throwValue => cases last
  | normal o =>
    cases last
    exact resume_iff.mpr ⟨rfl,rfl,u,(enter_iff ok write).mpr
      ⟨w,located.mp look,RegExpExec.request_iff.mp call⟩,exact_iff.mpr rfl⟩

theorem old_iff {x : Input} (ok : Flow.PatternProtocol.Models machine m op)
    (write : Flow.OrdinaryAccess.Dispatches machine fire op.setter) :
    (∃ p, Runs machine (resume m op RegExpWord.generatorId x.request phase p) h r t) ↔
      Returned op x phase h r ∧ t = r.heap := by
  rw [any_result ok write]
  exact ⟨fun ⟨eq,phaseAt,seen⟩ => ⟨⟨IteratorObjects.accepts_iff.mpr rfl,seen,phaseAt⟩,eq⟩,
    fun ⟨run,eq⟩ => ⟨eq,run.captured,run.applied⟩⟩

theorem next_iff {x : Input} (ok : Flow.PatternProtocol.Models machine m op)
    (write : Flow.OrdinaryAccess.Dispatches machine fire op.setter) :
    Runs machine (resume m op RegExpWord.generatorId x.request phase {}) h r t ↔
      RegExpActions.next op x phase h = some r ∧ t = r.heap :=
  result_iff ok write

end JsProof.Test262.RegExpActions.AdvanceFlow

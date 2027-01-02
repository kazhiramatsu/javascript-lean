import FlowClassRegExpMatchCall

/-! Connect the matcher and each next operation on the exact heap
    produced by the preceding call. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpMatchIterator.MatchFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence isolate isolate_eq)
open Flow.Linear.Commands (receipt)
open RegExpMatch (Literal Site)
open RegExpMatch.SpeciesFlow (set set_effect lookup reserve flags define_flags)
open RegExpMatchInput (Change resultText nullish change argument setup Prepared)
open RegExpContext.ContextFlow (Plan heapCell)
open RegExpCursor.CursorFlow (literalFields record_effect)
open RegExpSteps.StepFlow (Schedule comparePlan Sequence)
open StringScripts (State World proto)
open StringScripts.StringFlow (Code V allocate)
open SpeciesConstructor (ctorKey)
open StringFlags (Realm)
open Values (Text)
variable {h t : World} {x : Row} {s : Site Unit} {a : V} {l : Literal} {op : Change}

def row (p : Schedule) (x : Row) : Code Unit :=
  (Flow.Linear.expectTrue x.literal.valid).bind fun _ =>
  (start x).bind fun arg =>
  (invoke arg.1 arg.2).bind fun q =>
    comparePlan q .active p x.expected

theorem row_iff {p} :
    Runs machine (row p x) h () t ↔
      x.literal.valid = true ∧ ∃ site arg q u code,
      Prepared h x.literal x.subject x.change site arg ∧ site.Executed absent arg (.normal q,u) ∧
      RegExpSteps.compile q.matcher = some code ∧ Sequence q .active p u x.expected t := by
  rw [row,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,guarded,rest⟩
    obtain ⟨valid,rfl⟩ := (Flow.Linear.Confirms.test ..).run.mp guarded
    obtain ⟨⟨s,v⟩,_,began,tail⟩ := Runs.bind_iff.mp rest
    obtain ⟨prep,rfl⟩ := start_iff.mp began
    obtain ⟨q,u,called,seen⟩ := Runs.bind_iff.mp tail
    obtain ⟨hit,code,compiled⟩ := invoke_iff.mp called
    exact ⟨valid,s,v,q,u,code,prepared_iff.mp prep,hit,compiled,Flow.VM.execution_iff.mpr seen⟩
  rintro ⟨valid,s,v,q,u,code,prep,hit,compiled,seen⟩
  refine ⟨(),h,(Flow.Linear.Confirms.test ..).run.mpr ⟨valid,rfl⟩,?_⟩
  exact .bind (start_iff.mpr ⟨prepared_iff.mpr prep,rfl⟩)
    (.bind (invoke_iff.mpr ⟨hit,code,compiled⟩) (Flow.VM.execution_iff.mp seen))

theorem exact_row : Runs machine (row [] x) h () t ↔ step h x = some t := by
  rw [row_iff]
  constructor
  · rintro ⟨valid,s,v,q,u,code,prep,hit,compiled,seen⟩
    rw [step,ite_eq_left valid,prepared_iff.mpr prep]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [site_iff.mp hit]
    dsimp only [Option.bind_some]
    rw [compiled]
    exact RegExpSteps.StepFlow.exact_iff.mp seen
  intro ok
  unfold step at ok
  have valid := (checked ok).1
  rw [ite_eq_left valid] at ok
  obtain ⟨⟨s,arg⟩,prep,tail⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨out,u⟩,call,final⟩ := Assign.bind_some_iff.mp tail
  cases out with
  | typeError | throwValue => cases final
  | normal q =>
    obtain ⟨code,compiled,seen⟩ := Assign.bind_some_iff.mp final
    exact ⟨valid,s,arg,q,u,code,prepared_iff.mp prep,site_iff.mpr call,compiled,
      RegExpSteps.StepFlow.exact_iff.mpr seen⟩

theorem flexible_row : (∃ p, Runs machine (row p x) h () t) ↔ Checked h x t := by
  constructor
  · rintro ⟨p,done⟩
    obtain ⟨valid,s,v,q,u,code,prep,hit,compiled,seen⟩ := row_iff.mp done
    exact ⟨valid,s,v,q,u,code,prep,hit,compiled,RegExpSteps.StepFlow.flexible_iff.mp ⟨p,seen⟩⟩
  rintro ⟨valid,s,v,q,u,code,prep,hit,compiled,seen⟩
  obtain ⟨p,run⟩ := RegExpSteps.StepFlow.flexible_iff.mpr seen
  exact ⟨p,row_iff.mpr ⟨valid,s,v,q,u,code,prep,hit,compiled,run⟩⟩

end JsProof.Test262.RegExpMatchIterator.MatchFlow

import FlowClassStringTrimExamine

/-! A second call reads the original receiver after trimming. Absence of this observation preserves the heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringTrim.TrimFlow
open Objects
open Objects.Strings
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine effect sequence expectTrue Confirms insist insisting)
open StringScripts (World State getter)
open StringScripts.StringFlow (Code V OutcomeCode fire fires)
open StringMethodLoan.LoanFlow (resolve resolve_iff)

def again (x : V) : Option Text → Code Unit
  | none => .done ()
  | some expected =>
    (resolve toStringMethod x).bind fun _ =>
    .read fun h =>
      match textOf h x with
      | some (.primitive (.text s)) => expectTrue (Harness.same (.text s) (.text expected))
      | _ => .blocked "toString is not applicable to this receiver"

theorem again_iff {x next h t} : Runs machine (again x next) h () t ↔ Readback h x next t := by
  constructor
  · intro ran
    cases next with
    | none => cases ran; exact .skip
    | some expected =>
      obtain ⟨_,u,read,checked⟩ := Runs.bind_iff.mp ran
      rw [Runs.read_iff] at checked
      cases got : textOf u x with
      | none => rw [got] at checked; cases checked
      | some v =>
        rw [got] at checked
        cases v with
        | primitive d =>
          cases d <;> try cases checked
          obtain ⟨test,eq⟩ := (Confirms.test ..).run.mp checked
          cases eq
          exact .same (resolve_iff.mp read) got test
        | _ => cases checked
  intro observed
  cases observed with
  | skip => exact .done
  | same read value same =>
    refine .bind (resolve_iff.mpr read) (.read ?_)
    rw [value]
    exact (Confirms.test ..).run.mpr ⟨same,rfl⟩

theorem readback_iff {x next h t} : readback h x next = some t ↔ Readback h x next t := by
  refine ⟨read_back,?_⟩
  intro seen
  cases seen with
  | skip => rfl
  | same read value same =>
    rw [readback,RegExpActions.AdvanceFlow.located.mpr read]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [value]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [guard,ite_eq_left same]
    rfl

end JsProof.Test262.StringTrim.TrimFlow

import Test262ArgumentProbeState
import Test262ArgumentProbeRead

/-! For every group, build a derivation that includes the evaluated
argument list, its fresh activation, the completion and the heap that
is visible to the enclosing guard or to the exception handler. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000

namespace JsProof.Test262.ArgumentProbes
open Objects DescriptorScripts

def parseProgram := Read.program

def Observed (strict helper : Bool) (p : Probe) : Prop :=
  ∃ values result, p.actuals.mapM scalarValue = some values ∧
    values.length ≤ Arrays.maxLength ∧
    run strict (activation strict values) p.operation = some result ∧
    verify helper strict p.check result = some true

theorem observe_iff {strict helper : Bool} {p : Probe} :
    observe strict helper p = some true ↔ Observed strict helper p := by
  unfold observe Observed
  constructor
  · intro ok
    obtain ⟨vs,args,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨small,tail⟩ := guard_then.mp rest
    obtain ⟨result,ran,verified⟩ := Assign.bind_some_iff.mp tail
    exact ⟨vs,result,args,of_decide_eq_true small,ran,verified⟩
  · rintro ⟨vs,result,args,small,ran,verified⟩
    exact Assign.bind_some_iff.mpr ⟨vs,args,guard_then.mpr ⟨decide_eq_true small,
      Assign.bind_some_iff.mpr ⟨result,ran,verified⟩⟩⟩

inductive Checked (strict helper : Bool) : Program → Prop where
  | done : Checked strict helper []
  | more {p : Probe} {ps : Program} :
      Observed strict helper p → Checked strict helper ps → Checked strict helper (p::ps)

theorem all_iff {strict helper : Bool} {ps : Program} :
    all strict helper ps = true ↔ Checked strict helper ps := by
  constructor
  · induction ps with
    | nil => intro; exact .done
    | cons p ps ih =>
      rw [all,Bool.and_eq_true]
      rintro ⟨yes,tail⟩
      refine .more (observe_iff.mp ?_) (ih tail)
      cases eq : observe strict helper p with
      | none => rw [eq] at yes; cases yes
      | some b => rw [eq] at yes; exact congrArg some yes
  · intro checks
    induction checks with
    | done => rfl
    | more one _ ih =>
      rw [all,observe_iff.mpr one,ih]
      rfl

theorem Checked.every {strict helper : Bool} {ps : Program} (ok : Checked strict helper ps)
    {p : Probe} (mem : p ∈ ps) : Observed strict helper p := by
  induction ok with
  | done => cases mem
  | more one _ ih =>
    cases mem with
    | head => exact one
    | tail _ before => exact ih before

def Completes (strict helper : Bool) (ps : Program) : Prop :=
  ps.isEmpty = false ∧ Checked strict helper ps

theorem check_iff {m : Modes} {helper : Bool} {p : Program} :
    check m helper p = true ↔
      ∀ strict, m.includes strict = true → Completes strict helper p := by
  simp only [check,Bool.and_eq_true,Bool.not_eq_true']
  constructor
  · rintro ⟨⟨observed,sloppy⟩,strict⟩ mode required
    refine ⟨observed,all_iff.mp ?_⟩
    cases mode
    · rw [required] at sloppy
      exact sloppy
    · rw [required] at strict
      exact strict
  · intro ok
    have holds : ∀ strict, (!m.includes strict || all strict helper p) = true := by
      intro strict
      cases test : m.includes strict with
      | true => exact all_iff.mpr (ok strict test).2
      | false => rfl
    refine ⟨⟨?_,holds false⟩,holds true⟩
    cases m with
    | strict => exact (ok true rfl).1
    | _ => exact (ok false rfl).1

end JsProof.Test262.ArgumentProbes

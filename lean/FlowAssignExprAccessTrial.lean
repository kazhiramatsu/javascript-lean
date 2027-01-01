import FlowAssignExprArithmetic
import FlowObjectAccept
import FlowSeries
import Test262CompoundAccess

/-!
Property assignment trials on fresh literal receivers. Base and index
setup feed the assignment machine. The thrown object is inspected in
the exact world reached by the failed assignment. A missing computation
has no observation and cannot simulate a thrown value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.CompoundAccessComposition
open Values Objects CompoundAccess
open GeneratorMeta (V flag num unpack repack guarded)
open Objects.Compound (Operator Binary Actions)
open Flow (Runs)
open Flow.ObjectEffect (normal inspect require prepare lift next)
open ObjectBox (World State)
variable {strict : Bool} {h t : World} {v : V} {r : Objects.Completion V}

abbrev Code := Flow.Plan World Empty Unit
abbrev Runtime := Flow.System World Empty Unit
abbrev expansion : Flow.Expansion World Empty Unit := Empty.elim
variable {sys : Runtime} {plan : Run} {trial : Trial} {xs ys : List Trial}

def operation (plan : Run) : Code (Objects.Completion V) :=
  .write plan.start (Flow.AssignExpr.compile plan.actions
    (Flow.AssignExpr.usingArithmetic plan.actions Compound.arithmetic) plan.op)

def ArithmeticOK (plan : Run) : Prop :=
  ∀ h b x y, plan.actions.apply h b x y = Compound.calculate b h x y

theorem operation_iff (ready : ArithmeticOK plan) :
    Runs sys (operation plan) h r t ↔ plan.Executed (r,t) :=
  Runs.write_iff.trans (Flow.AssignExpr.operation_iff ready)

def attempt (strict : Bool) (trial : Trial) : Code Unit :=
  .read fun h => (operation (trial.plan strict h)).bind fun result =>
    prepare fun t => matchError trial.expected (result,t)

theorem trial_iff : Runs sys (attempt strict trial) h () t ↔ trial.Passed strict h t := by
  rw [attempt,Runs.read_iff,Runs.bind_iff]
  have ok : ArithmeticOK (trial.plan strict h) := by
    unfold Trial.plan
    dsimp only
    intro _ _ _ _
    rfl
  constructor
  · rintro ⟨out,_,ran,seen⟩
    obtain ⟨observed,rfl⟩ := matches_iff.mp (Flow.ObjectEffect.prepare_iff.mp seen)
    exact ⟨out,(operation_iff ok).mp ran,observed⟩
  · rintro ⟨_,ran,seen⟩
    exact ⟨_,_,(operation_iff ok).mpr ran,
      Flow.ObjectEffect.prepare_iff.mpr (matches_iff.mpr ⟨seen,rfl⟩)⟩

def attempts (strict : Bool) : List Trial → Code Unit := Flow.Series.compile (attempt strict)

theorem attempts_iff : Runs sys (attempts strict xs) h () t ↔ PassedTrials strict h xs t := by
  induction xs generalizing h with
  | nil =>
    rw [attempts,Flow.Series.empty]
    exact ⟨fun e => by cases e; exact .done,fun p => by cases p; rfl⟩
  | cons trial tail ih =>
    rw [attempts,Flow.Series.cons]
    constructor
    · rintro ⟨_,ran,rest⟩; exact .next (trial_iff.mp ran) (ih.mp rest)
    · intro ok
      cases ok with
      | next ran rest => exact ⟨_,trial_iff.mpr ran,ih.mpr rest⟩

theorem append_iff : Runs sys (attempts strict (xs ++ ys)) h () t ↔
    ∃ mid, Runs sys (attempts strict xs) h () mid ∧ Runs sys (attempts strict ys) mid () t :=
  Flow.Series.append

end JsProof.Test262.CompoundAccessComposition

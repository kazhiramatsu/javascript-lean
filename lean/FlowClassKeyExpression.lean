import FlowClassKeyAction

/-! Independent uninstrumented expression plans. A successful split
    run with a validated key hook also gives a VM trace from the same
    pre-conversion world for the full super expression in either mode. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.SuperKey.KeyFlow
open Objects
open GeneratorMeta (V key str num flag)
open ObjectBox (World State put)
open CompoundAccess (constant)
open SuperMethod.MethodFlow (Code Answer Dispatcher make)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)
open ObjectBox (Brand)
open Flow.Linear.Commands (receipt)
open ObjectBox.BoxFlow (load load_effect)
open Flow.OrdinarySuper
open Flow.Effect (Implements)

def literal (v : V) : Code Answer := .done (.normal v)

theorem constant_iff (v) : Implements machine (literal v) (constant v) :=
  Implements.done _

def expression (strict : Bool) (s : Site) (a : Action) : Code Answer :=
  let self := Objects.Value.object s.home
  let index := Objects.Value.object s.index
  match a with
  | .get =>
    Flow.OrdinaryReference.evaluate s.ops (setter s) s.home (literal self) (literal index)
  | .put v =>
    assignment s.ops (setter s) strict s.home (literal self) (literal index) (literal v)
  | .add v =>
    let act := SuperRef.compound s.ops strict s.home (constant self) (constant index)
      (constant v) (fun h op => Compound.calculate op h)
    Flow.AssignExpr.compile act
      (compounds s.ops (setter s) strict s.home
        (literal self) (literal index) (literal v) Compound.arithmetic) (.binary .add)
  | .inc =>
    let act := SuperRef.update s.ops strict s.home (constant self) (constant index)
      Compound.arithmetic sum
    Flow.UpdateExpr.compile act
      (updates s.ops (setter s) strict s.home (literal self) (literal index) Compound.arithmetic)
      prefixInc

theorem expression_iff {strict s a v w} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (expression strict s a) s.heap)
      (Flow.VM.start (.done (.normal v)) w) ↔ a.Ran strict s v w := by
  rw [Flow.VM.execution_iff]
  have got : Implements machine (literal (.object s.home)) (constant (.object s.home)) := constant_iff _
  have keyed : Implements machine (literal (.object s.index)) (constant (.object s.index)) := constant_iff _
  cases a with
  | get => exact Flow.OrdinaryReference.evaluate_iff s.home (calls s) got keyed
  | put v =>
    exact (assignment_iff (calls s) got keyed (constant_iff v) strict s.home).trans
      Objects.Assignment.run_iff
  | add v =>
    exact Flow.AssignExpr.compile_iff (op := .binary .add)
      (compound_parts (calls s) got keyed (constant_iff v) strict s.home Compound.arithmetic)
  | inc =>
    exact Flow.UpdateExpr.compile_iff (op := prefixInc)
      (update_parts (calls s) got keyed strict s.home Compound.arithmetic sum)

theorem joined_trace {s a h v w} (strict : Bool)
    (first : Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (capture s) s.heap)
      (Flow.VM.start (.done ()) h))
    (second : Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (action s a) h)
      (Flow.VM.start (.done v) w)) :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (expression strict s a) s.heap)
      (Flow.VM.start (.done (.normal v)) w) :=
  expression_iff.mpr (traced strict
    (moved_iff.mp ((Flow.Linear.Commands.trace (capture_effect s)).mp first))
    (action_iff.mp second))

end JsProof.Test262.SuperKey.KeyFlow

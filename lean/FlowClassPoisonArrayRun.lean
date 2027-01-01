import FlowClassPoisonArray

/-! Perform the inherited default Array construction and a subsequent
    length lookup in the resulting world, retaining any read effects. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.SuperPoison.PoisonFlow
open Values (Text)
open Objects
open GeneratorMeta (V key num)
open ObjectBox (World State)
open CompoundAccess (plain constant)
open SuperMethod.MethodFlow (Code Answer make layout Dispatcher)
open ObjectBox (Brand)
open Flow.Linear.Commands (receipt)
open Flow.OrdinaryAccess (get get_iff set set_iff)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test onBlocked)
open Flow.Effect (Implements)

def array (mode : LayoutMode) (msg : Text) (n expected : Nat) : Code Unit :=
  (layout (some arrayParent)).bind fun cls =>
  (forward mode msg n cls.ctor).bind fun
    | .normal id =>
      .read fun h =>
      (get (fire msg) id Assign.lengthKey (.object id) h.nodes.length).bind fun
        | .normal len => insist (decide (len = num expected)) (.done ())
        | _ => .blocked "length access failed"
    | _ => .blocked "default derived construction failed"

theorem array_effect (mode msg n expected) :
    effect (array mode msg n expected) (ready mode) =
      (arrayTest mode msg n expected).map receipt := by
  rw [array,sequence,show effect (layout (some arrayParent)) (ready mode) =
    some (arrayClass mode) from rfl]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,forward_effect,arrayTest,arrayRun]
  cases DefaultDerived.run (classOps mode msg) [num n] (arrayClass mode).1.ctor
      (arrayClass mode).2 with
  | mk result h =>
    cases result with
    | normal id =>
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [effect,sequence,effect_of_implements (get_iff (dispatch msg) ..)]
      cases Objects.get (calls msg) h id Assign.lengthKey (.object id) h.nodes.length with
      | none => rfl
      | some pair =>
        rcases pair with ⟨x,t⟩
        cases x with
        | normal len =>
          dsimp only [Option.bind_eq_bind,Option.bind_some]
          cases decide (len = num expected) <;> rfl
        | _ => rfl
    | _ => rfl

end JsProof.Test262.SuperPoison.PoisonFlow

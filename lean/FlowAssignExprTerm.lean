import FlowAssignExprArithmetic
import FlowObjectAccept
import Test262Compound

/-!
Compound profile expressions use the exact operand evaluator for the leaf
forms. A compound expression may return a command value only on a normal
exit. Its embedded operation still has both abrupt exits.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.CompoundComposition
open Values Objects
open JsProof.Test262.Compound
open ObjectBox (World State)
open GeneratorMeta (V flag num)
open Objects.Compound (Operator Binary Actions Arithmetic)
open Flow.Effect (Implements)
open Flow.ObjectEffect (normal inspect require)
open Flow (Runs)

abbrev Code := Flow.Plan World Empty Unit
abbrev Runtime := Flow.System World Empty Unit
abbrev expansion : Flow.Expansion World Empty Unit := Empty.elim

variable {sys : Runtime} {h t : World} {v : V} {x : String}
  {op : Operator} {arg : Operand} {r : Objects.Completion V} {e : Compound.Expr}

def operation (x : String) (op : Operator) (arg : Operand) :
    Code (Objects.Completion V) :=
  let a := actions x arg
  Flow.AssignExpr.compile a (Flow.AssignExpr.usingArithmetic a arithmetic) op

theorem operation_iff :
    Runs sys (operation x op arg) h r t ↔ Objects.Compound.Executes (actions x arg) op h (r,t) :=
  Flow.AssignExpr.operation_iff (fun _ _ _ _ => rfl)

def expr : Compound.Expr → Code V
  | .operand arg => .action (fun h => evaluate h arg) "invalid operand"
  | .isNaN x => .action (fun h => (testNaN h x).map fun v => (v,h)) "invalid isNaN argument"
  | .update x op arg => normal (operation x op arg) Flow.Plan.done

theorem expr_iff : Runs sys (expr e) h v t ↔ Evaluates h e v t := by
  cases e with
  | operand arg =>
    rw [expr,Runs.action_iff]
    exact ⟨Evaluates.operand,fun p => by cases p; assumption⟩
  | isNaN x =>
    rw [expr,Runs.action_iff]
    constructor
    · intro ok
      cases hit : testNaN h x with
      | none => rw [hit] at ok; cases ok
      | some y => rw [hit] at ok; cases ok; exact .isNaN hit
    · intro ok
      cases ok with
      | isNaN hit => rw [hit]; rfl
  | update x op arg =>
    rw [expr,Flow.ObjectEffect.normal_iff]
    constructor
    · rintro ⟨_,_,op,done⟩
      cases done
      exact .update (operation_iff.mp op)
    · intro ok
      cases ok with
      | update hit => exact ⟨_,_,operation_iff.mpr hit,.done⟩

theorem evaluate_iff : Runs sys (expr e) h v t ↔ evaluateExpr h e = some (v,t) :=
  expr_iff.trans Compound.evaluate_iff.symm

end JsProof.Test262.CompoundComposition

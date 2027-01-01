import FlowIntegerInput
import Lean.Data.Json

/-! The proof is checked without a user-supplied Lean file.
The expression string is a display of the inferred postcondition. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false

namespace InferredFlow
open JsProof.Flow JsProof.JSCert.FlowBridge FlowIntegerInput
open Lean (Json toJson)

theorem module_result :
    ModuleResult FlowInput.source FlowInput.program (Analyze.specs entries) := inferred

#print axioms FlowInput.binding
#print axioms FlowIntegerInput.supported
#print axioms FlowIntegerInput.same
#print axioms InferredFlow.module_result

private def operator : Integers.Code → String
  | .add => "+"
  | .sub => "-"
  | .mul => "*"
  | .div => "/"
  | .mod => "%"
  | .exp => "**"
  | .shl => "<<"
  | .shr => ">>"
  | .ushr => ">>>"
  | .band => "&"
  | .bor => "|"
  | .bxor => "^"

private def display : ReadFormula.Term → String
  | .constant v _ =>
    match Integers.numberOf v with
    | some i => toString i ++ "n"
    | none => "?"
  | .arg key => key
  | .parens a => "(" ++ display a ++ ")"
  | .before j _ => Empty.elim j
  | @ArithmeticTree.Formula.prefixOp _ _ _ tag _ a =>
    let sign := match tag with
      | .negative => "-"
      | .positive => "+"
      | .complement => "~"
      | _ => "?"
    "(" ++ sign ++ display a ++ ")"
  | @ArithmeticTree.Formula.arithmetic _ _ _ code _ a b =>
    "(" ++ display a ++ " " ++ operator code ++ " " ++ display b ++ ")"
  | .choice isAnd a b =>
    "(" ++ display a ++ (if isAnd then " && " else " || ") ++ display b ++ ")"

private def claim (e : Analyze.Entry) := Json.mkObj [
  ("name",toJson e.fn.name),("parameters",toJson e.fn.params),
  ("exported",toJson e.fn.exported),("expression",toJson (display e.formula))]

#eval IO.println ("inferred " ++ (Json.mkObj [
  ("source",toJson FlowInput.source),("depth",toJson depth),
  ("functions",toJson (entries.map claim))]).compress)

end InferredFlow

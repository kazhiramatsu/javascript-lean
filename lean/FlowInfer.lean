import FlowLinkedInput
import Lean.Data.Json

/-! The proof is checked without a user-supplied Lean file.
The expression string is a display of the inferred postcondition. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false

namespace InferredFlow
open JsProof.Flow JsProof.JSCert.FlowBridge FlowLinkedInput
open Lean (Json toJson)

theorem module_result :
    ModuleResult FlowInput.source FlowInput.program (Assembly.specs entries) := inferred

#print axioms FlowInput.binding
#print axioms FlowLinkedInput.supported
#print axioms InferredFlow.module_result

private def operator : Binary → String
  | .add => "+"
  | .sub => "-"
  | .mul => "*"
  | .div => "/"
  | .rem => "%"
  | .exp => "**"
  | .shl => "<<"
  | .shr => ">>"
  | .ushr => ">>>"
  | .band => "&"
  | .bor => "|"
  | .bxor => "^"
  | .andOp => "&&"
  | .orOp => "||"
  | _ => "?"

private def display : Nat → JsProof.Flow.Expr → String
  | _+1, .lit (.primitive (.big z)) => toString z ++ "n"
  | _+1, .ident key => key
  | n+1, .unary op a =>
    let sign := match op with
      | .neg => "-"
      | .pos => "+"
      | .complement => "~"
      | _ => "?"
    "(" ++ sign ++ display n a ++ ")"
  | n+1, .binary op a b =>
    "(" ++ display n a ++ " " ++ operator op ++ " " ++ display n b ++ ")"
  | n+1, .call (.ident name) args =>
    name ++ "(" ++ String.intercalate ", " (args.map (display n)) ++ ")"
  | _, _ => "?"

private def claim (fn : JsProof.Flow.Decl) : Json :=
  let expression := match fn.body with
    | [.ret e] => display depth e
    | _ => "?"
  Json.mkObj [
    ("name",toJson fn.name),("parameters",toJson fn.params),
    ("exported",toJson fn.exported),("expression",toJson expression)]

#eval IO.println ("inferred " ++ (Json.mkObj [
  ("source",toJson FlowInput.source),("depth",toJson depth),
  ("functions",toJson (FlowInput.program.map claim))]).compress)

end InferredFlow

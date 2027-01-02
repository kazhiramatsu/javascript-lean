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
  | .eq => "==="
  | .ne => "!=="
  | .loose invert => if invert then "!=" else "=="
  | .lt => "<"
  | .gt => ">"
  | .le => "<="
  | .ge => ">="
  | .andOp => "&&"
  | .orOp => "||"
  | .coalesce => "??"

private def display : Nat → JsProof.Flow.Expr → String
  | _+1, .lit (.primitive (.big z)) => toString z ++ "n"
  | _+1, .lit (.primitive (.flag b)) => if b then "true" else "false"
  | _+1, .ident key => key
  | n+1, .unary op a =>
    let sign := match op with
      | .not => "!"
      | .neg => "-"
      | .pos => "+"
      | .complement => "~"
      | _ => "<unsupported>"
    let inner := display n a
    match a with
    | .update _ false _ => "(" ++ sign ++ "(" ++ inner ++ "))"
    | _ => "(" ++ sign ++ inner ++ ")"
  | n+1, .binary op a b =>
    "(" ++ display n a ++ " " ++ operator op ++ " " ++ display n b ++ ")"
  | n+1, .assign (.ident name) rhs => "(" ++ name ++ " = " ++ display n rhs ++ ")"
  | n+1, .modify op (.ident name) rhs => "(" ++ name ++ " " ++ operator op ++ "= " ++ display n rhs ++ ")"
  | _+1, .update inc post (.ident name) =>
    let sign := if inc then "++" else "--"
    if post then name ++ sign else sign ++ name
  | n+1, .choose c a b =>
    "(" ++ display n c ++ " ? " ++ display n a ++ " : " ++ display n b ++ ")"
  | n+1, .comma a b => "(" ++ display n a ++ ", " ++ display n b ++ ")"
  | n+1, .call (.ident name) args =>
    name ++ "(" ++ String.intercalate ", " (args.map (display n)) ++ ")"
  | _, _ => "<unsupported>"

private def statement : Nat → JsProof.Flow.Stmt → String
  | _+1, .ret e => "return " ++ display depth e ++ ";"
  | _+1, .declare writable name value =>
    (if writable then "let " else "const ") ++ name ++ " = " ++ display depth value ++ ";"
  | _+1, .expr (.assign (.ident name) rhs) => name ++ " = " ++ display (depth-1) rhs ++ ";"
  | _+1, .expr (.modify op (.ident name) rhs) =>
    name ++ " " ++ operator op ++ "= " ++ display (depth-1) rhs ++ ";"
  | _+1, .expr e => display depth e ++ ";"
  | _+1, .skip => ";"
  | n+1, .block ss => "{ " ++ String.intercalate " " (ss.map (statement n)) ++ " }"
  | n+1, .branch c yes no =>
    let first := "if (" ++ display depth c ++ ") " ++ statement n yes
    match no with
    | .skip => first
    | _ => first ++ " else " ++ statement n no
  | _, _ => "<unsupported>"

private def claim (fn : JsProof.Flow.Decl) : Json :=
  let behavior := match fn.body with
    | [.ret e] => ("expression",toJson (display depth e))
    | stmts => ("body",toJson (String.intercalate " " (stmts.map (statement depth))))
  Json.mkObj [
    ("name",toJson fn.name),("parameters",toJson fn.params),
    ("exported",toJson fn.exported),behavior]

#eval IO.println ("inferred " ++ (Json.mkObj [
  ("source",toJson FlowInput.source),("depth",toJson depth),
  ("functions",toJson (FlowInput.program.map claim))]).compress)

end InferredFlow

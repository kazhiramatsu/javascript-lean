import Test262CallbackBranch

/-! An empty, hoisted constructor receives an array prototype. Its
fresh instance f can inherit array methods and indexed elements, or
shadow individual properties. The initial setup consumes the declaration,
prototype replacement and new expression in their actual source order. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 9000

namespace JsProof.Test262.InheritedScripts
open Objects CallbackScripts

abbrev lexAll := CallbackScripts.lexAll
abbrev Reader := CallbackScripts.Parser.Reader
abbrev Tokens := CallbackScripts.Parser.Tokens

inductive Observe where
  | drop
  | bind (name : String)
  | truth
  | same (negate : Bool) (expected : CallbackScripts.Expr)
  | throws (fault : SearchEffects.Fault)
  deriving Repr, Lean.ToExpr

structure Dispatch where
  method : ArrayCallback.Method
  args : List Input
  result : Observe
  deriving Repr, Lean.ToExpr

inductive Command where
  | plain (s : CallbackScripts.Statement)
  | method (call : Dispatch)
  | brand (id : String) (expected : Bool)
  deriving Repr, Lean.ToExpr

structure Program where
  prototype : Input
  items : List Command
  deriving Repr, Lean.ToExpr

private def dispatch (call : CallbackScripts.Call) (observe : Observe) : Option Command :=
  match call.holder,call.explicit with
  | .basic (.basic (.name "f")),none => some (.method ⟨call.method,call.args,observe⟩)
  | _,_ => none

private def classify : CallbackScripts.Statement → Option Command
  | .bind true name (.call c) => dispatch c (.bind name)
  | .truth (.call c) => dispatch c .truth
  | .same neg (.call c) expected => do
    guard (!expected.methodCall)
    dispatch c (.same neg expected)
  | .throws fault c => dispatch c (.throws fault)
  | .skip c => dispatch c .drop
  | .setPrototype _ => none
  | s => if usesCallback s then none else some (.plain s)

private def endTest : Tokens → Option Tokens
  | [.rp] | [.comma,.text _,.rp] => some []
  | .rp :: .semi :: tail | .comma :: .text _ :: .rp :: .semi :: tail => some tail
  | _ => none

private def command : Reader Command
  | .word "assert" :: .lp :: .word "Array" :: .dot :: .word "isArray" :: .lp ::
      .word id :: .rp :: tail => do
    guard (variableName id)
    return (.brand id true,← endTest tail)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "Array" :: .dot ::
      .word "isArray" :: .lp :: .word id :: .rp :: .comma :: .word expected :: tail => do
    guard (variableName id && (expected == "true" || expected == "false"))
    return (.brand id (expected == "true"),← endTest tail)
  | xs => do
    let (s,tail) ← BranchScripts.statement xs
    return (← classify s,tail)

private def commands : Nat → Tokens → Option (List Command)
  | _,[] => some []
  | 0,_ => none
  | fuel+1,xs => do
    let (item,tail) ← command xs
    return item :: (← commands fuel tail)

private def array : Input → Bool
  | .construct _ | .basic (.array _) => true
  | _ => false

private def read : Tokens → Option Program
  | .word "foo" :: .dot :: .word "prototype" :: .gt :: xs => do
    let (prototype,.semi :: .word "function" :: .word "foo" :: .lp :: .rp :: .lc :: .rc ::
      .word "var" :: .word "f" :: .gt :: .word "new" :: .word "foo" :: .lp :: .rp ::
      .semi :: rest) ← CallbackScripts.Parser.input xs | none
    guard (array prototype)
    return ⟨prototype,← commands rest.length rest⟩
  | _ => none

def parse (ts : Lex.Tokens) := read (ts.map Lex.Token.kind)

def plain : Command → Option CallbackScripts.Statement
  | .plain s => some s
  | _ => none

def called : Command → Bool
  | .method _ => true
  | _ => false

def tested : Command → Bool
  | .plain s => asserts s
  | .brand .. => true
  | .method ⟨_,_,.truth⟩ | .method ⟨_,_,.throws _⟩ | .method ⟨_,_,.same ..⟩ => true
  | _ => false

end JsProof.Test262.InheritedScripts

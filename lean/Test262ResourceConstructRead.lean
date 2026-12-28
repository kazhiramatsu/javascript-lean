import Test262ResourceBrandRead
import ObjectResourceConstructor
import Test262ConstructorCalls

/-! Prototype checks and constructor probes. The method passed
to isConstructor and the method used in the new expression are
parsed separately and required to coincide. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.ResourceConstruct
open Objects ResourceStack ResourceBuiltin
open GeneratorMeta (V key ascii num flag str)
abbrev Tokens := Runtime.Tokens
abbrev lexAll := ResourceStack.lexAll

inductive Form where
  | typeOf | rootProto | holderProto | freshProto | noTarget
  | probe | method (m : Member)
  deriving Repr, Lean.ToExpr

def Form.helper : Form → Bool
  | .probe | .method _ => true
  | _ => false

structure Program where
  k : Family
  form : Form
  deriving Repr, Lean.ToExpr

namespace Parse
open JsProof.Test262.Runtime (Lexeme)
open ProtoRealm.Read (take word)
open ProxyCall.Read (assertionEnd)

def same : List Lexeme := [.word "assert",.dot,.word "sameValue",.lp]
def throws : List Lexeme := [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma]
def get : List Lexeme := [.word "Object",.dot,.word "getPrototypeOf",.lp]

def finish (ts : Tokens) (form : Form) : Option Form := do
  guard (← assertionEnd ts).isEmpty
  return form

def probe (k : Family) (ts : Tokens) : Option Form := do
  let t ← take (same ++ [.word "isConstructor",.lp,.word k.name]) ts
  if let some more := take [.rp,.comma,.word "true"] t then
    let rest ← take [.word "new",.word k.name,.lp,.rp,.semi] (← assertionEnd more)
    guard rest.isEmpty
    return .probe
  let (name,t) ← word (← take [.dot,.word "prototype",.dot] t)
  let m ← ResourceBrand.Parse.member k name
  let t ← assertionEnd (← take [.rp,.comma,.word "false"] t)
  let t ← take (throws ++ [.lp,.rp]) t
  ProxyOrigin.Read.sameLine t
  let t ← take [.arrow,.lc,.word "let",.word "stack",.eq,.word "new",.word k.name,.lp,
    .lc,.rc,.rp,.semi,.word "new",.word "stack",.dot,.word name,.lp,.rp,.semi,.rc] t
  finish t (.method m)

def form (k : Family) (ts : Tokens) : Option Form := do
  if let some t := take (same ++ [.word "typeof",.word k.name,.comma,.str (ascii "function")]) ts then
    return ← finish t .typeOf
  if let some t := take (same ++ get ++ [.word k.name,.rp,.comma,.word "Function",.dot,
      .word "prototype"]) ts then return ← finish t .rootProto
  if let some t := take ([.word "var",.word "proto",.eq] ++ get ++
      [.word k.name,.dot,.word "prototype",.rp,.semi] ++ same ++
      [.word "proto",.comma,.word "Object",.dot,.word "prototype"]) ts then
    return ← finish t .holderProto
  if let some t := take ([.word "var",.word "stack",.eq,.word "new",.word k.name,.lp,.rp,.semi] ++
      same ++ get ++ [.word "stack",.rp,.comma,.word k.name,.dot,.word "prototype"]) ts then
    return ← finish t .freshProto
  if let some t := take (throws ++ [.word "function",.lp,.rp,.lc,.word k.name,.lp,.rp,.semi,.rc]) ts then
    return ← finish t .noTarget
  probe k ts
end Parse

def parse (ts : Tokens) : Option Program :=
  [Resources.Kind.sync,.async].findSome? fun k => (Parse.form k ts).map (Program.mk k)

end JsProof.Test262.ResourceConstruct

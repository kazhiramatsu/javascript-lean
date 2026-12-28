import Test262WeakFreshScan

/-!
Sole source of observations before and after the loops is equality of
constructor-related values. The cleanup function may have a throwing
body. Neither the body nor its diagnostic string is discarded by the
reader. Both for-of statements, loop bindings and templates are read.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.WeakFresh
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (V Store key str flag num unpack repack guarded)
open WeakLife (Brand Operand proto eval)
open KeyedTable (State verifyRead)
open Weak (Action Frame)
open ObjectBox (World)
open CompoundAccess (plain)

inductive Input where
  | target
  | callback (error : Option Text)
  deriving Repr, Lean.ToExpr

def Input.brand : Input → Brand
  | .target => .ref
  | .callback _ => .registry

def Input.operand : Input → Operand
  | .target => .leaf .blank
  | .callback _ => .closure

structure Program where
  arg : String
  input : Input
  owner : String
  before : List WeakLife.Command
  after : List WeakLife.Command
  deriving Repr, Lean.ToExpr

namespace Read
open WeakLife.Read (brand name same)
open KeyedTable.Read (take text Reader)

def input : Reader Input := fun t => do
  if let some t := take [.lc,.rc] t then return (.target,t)
  let t ← take [.word "function",.lp,.rp,.lc] t
  if let some t := take [.rc] t then return (.callback none,t)
  let ⟨.word "new",_,false⟩::t ← take [.word "throw"] t | none
  let (s,t) ← text (← take [.word "Test262Error",.lp] t)
  return (.callback (some s),← take [.rp,.semi,.rc] t)

def visible (arg owner : String) : WeakLife.Command → Bool
  | .same _ (.plain (.leaf (.protoOf x))) (.proto _) => x == owner
  | .same _ (.plain (.leaf (.localVar x))) (.leaf (.localVar y)) => x == owner && y == arg
  | .same _ (.instanceOf x _) (.leaf (.literal (.flag _))) => x == owner
  | _ => false

def claims (arg owner : String) : Nat → Reader (List WeakLife.Command)
  | 0 => fun t => some ([],t)
  | n+1 => fun t => do
    if let some (c,t) := same t then
      guard (visible arg owner c)
      let (cs,t) ← claims arg owner n t
      return (c::cs,t)
    return ([],t)

def loop (owner : String) (symbols : Bool) (t : Tokens) : Option Tokens := do
  let method := if symbols then "getOwnPropertySymbols" else "getOwnPropertyNames"
  let (variableName,t) ← name (← take [.word "for",.lp,.word "let"] t)
  guard (variableName != owner && variableName != "assert")
  take [.word "of",.word "Object",.dot,.word method,.lp,.word owner,.rp,.rp,.lc,
    .word "assert",.lp,.word "false",.comma,.word (mark symbols variableName),.rp,.semi,.rc] t

def program (t : Tokens) : Option Program := do
  let (arg,t) ← name (← take [.word "var"] t)
  let (src,t) ← input (← take [.eq] t)
  let (owner,t) ← name (← take [.semi,.word "var"] t)
  guard (arg != owner)
  let (b,t) ← brand (← take [.eq,.word "new"] t)
  guard (decide (src.brand = b))
  let (pre,t) ← claims arg owner 8 (← take [.lp,.word arg,.rp,.semi] t)
  let t ← loop owner false t
  let t ← loop owner true t
  let (post,[]) ← claims arg owner 8 t | none
  return ⟨arg,src,owner,pre,post⟩

end Read

def parse := Read.program
end JsProof.Test262.WeakFresh

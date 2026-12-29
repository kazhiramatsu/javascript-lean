import Test262AsyncDisposeState
import Test262KeyedShapeSyntax
import Test262KeyedScan

/-!
Strict and sloppy Scripts have the same bindings here. The one
optional semicolon demands an actual intervening LineTerminator.
The return and throw operands, async function and postfix increment
all check their restricted-production boundaries.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncDispose
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Assignment.Closing (Hooks returnKey)
open GeneratorMeta (Probe ascii)
open ArrayCallback (argumentRecord argument_length indexValue)

abbrev Tokens := Lex.Tokens
def lexAll := KeyedScan.lexAll

inductive Profile where
  | surface | descriptor | request
  deriving DecidableEq, Repr, Lean.ToExpr

inductive Program where
  | typeOf (expected : Text)
  | instance
  | probe (field : Option Text) (claims : Probe)
  | call (p : Plan) (expected : List Datum)
  deriving Repr, Lean.ToExpr

def Program.profile : Program → Profile
  | .probe .. => .descriptor
  | .call .. => .request
  | _ => .surface

namespace Read
open KeyedTable.Read (take word text datum Atom Reader)

def asyncFn (t : Tokens) : Option Tokens := do
  let ⟨.word "function",_,false⟩ :: rest ← take [.word "async"] t | none
  return rest

def sameLine : Tokens → Option Tokens
  | t@(⟨_,_,false⟩::_) => some t
  | _ => none

def terminate : Tokens → Option Tokens
  | ⟨.semi,_,_⟩::t => some t
  | t@(⟨.word _,_,true⟩::_) => some t
  | _ => none

def prototype (t : Tokens) : Option Tokens := do
  let t ← take [.word "*",.word "generator",.lp,.rp,.lc,.rc,.word "const",
    .word "AsyncIteratorPrototype",.eq,.word "Object",.dot,.word "getPrototypeOf",.lp,
    .word "Object",.dot,.word "getPrototypeOf",.lp,.word "generator",.dot,
    .word "prototype",.rp,.rp] (← asyncFn t)
  terminate t

def member (name : String) := take [.word name,.lb,.word "Symbol",.dot,.word "asyncDispose",.rb]
def owner := "AsyncIteratorPrototype"

def surface (t : Tokens) : Option Program := do
  if let some t := take [.word "assert",.lp] t then
    let [] ← take [.lp,.rp,.word "instanceof",.word "Promise",.rp,.semi] (← member owner t) | none
    return .instance
  if let some t := take [.word "assert",.dot,.word "sameValue",.lp,.word "typeof"] t then
    let (val,t) ← text (← take [.comma] (← member owner t))
    let [] ← take [.rp,.semi] t | none
    return .typeOf val
  let t ← take [.word "verifyProperty",.lp] t
  if let some t := member owner t then
    let (name,t) ← text (← take [.comma] t)
    guard (decide (name = ascii "length" ∨ name = ascii "name"))
    return .probe (some name) (← KeyedShape.Read.probe t)
  let t ← take [.word owner,.comma,.word "Symbol",.dot,.word "asyncDispose"] t
  return .probe none (← KeyedShape.Read.probe t)

def start (t : Tokens) : Option Tokens := do
  take [.lp,.rp,.lc] (← asyncFn (← take [.word "asyncTest",.lp] t))

def assertVal (name : String) : Reader Datum := fun t => do
  let (v,t) ← datum (← take [.word "assert",.dot,.word "sameValue",.lp,.word name,.comma] t)
  return (v,← take [.rp,.semi] t)

def success (t : Tokens) : Option Program := do
  let t ← prototype (← start t)
  let t ← take [.word "const",.word "iter",.eq,.word "Object",.dot,.word "create",.lp,
    .word owner,.rp,.semi,.word "var",.word "returnCalled",.eq,.word "false",.semi,
    .word "var",.word "argumentCount",.eq,.decimal 0,.semi,
    .word "iter",.dot,.word "return",.eq] t
  let t ← take [.lp,.rp,.lc,.word "argumentCount",.eq,.word "arguments",.dot,.word "length",
    .semi,.word "returnCalled",.eq,.word "true",.semi,.word "return"] (← asyncFn t)
  let (.flag done,t) ← datum (← take [.lc,.word "done",.colon] (← sameLine t)) | none
  let t ← take [.rc,.semi,.rc,.semi,.word "await"] t
  let t ← take [.lp,.rp,.semi] (← member "iter" t)
  let (called,t) ← assertVal "returnCalled" t
  let (n,t) ← assertVal "argumentCount" t
  let [] ← take [.rc,.rp,.semi] t | none
  return .call (.method done) [called,n]


def abrupt (getter : Bool) (t : Tokens) : Option (Plan × Tokens) := do
  if let some t := take [.word "throw"] t then
    let t ← take [.word "new",.word "CatchError",.lp,.rp,.semi] (← sameLine t)
    return (if getter then .getter else .thrown,t)
  guard (!getter)
  let t ← sameLine (← take [.word "return"] t)
  let t ← take [.word "Promise",.dot,.word "reject",.lp,.word "new",.word "CatchError",
    .lp,.rp,.rp,.semi] t
  return (.rejected,t)

def counter (t : Tokens) : Option (Plan × String × Tokens) := do
  let (name,t) ← word (← take [.word "var"] t)
  let t ← take [.eq,.decimal 0,.semi,.word "function",.word "CatchError",.lp,.rp,.lc,.rc,
    .word "const",.word "obj",.eq,.lc] t
  let getter := take [.word "get"] t
  guard (name = if getter.isSome then "returnGetCount" else "returnCount")
  let t ← take [.word "return",.lp,.rp,.lc,.word name] (getter.getD t)
  let (p,t) ← abrupt getter.isSome (← take [.semi] (← KeyedScan.postfixInc t))
  return (p,name,← take [.rc,.rc,.semi] t)

def rejection (t : Tokens) : Option Program := do
  let (p,name,t) ← counter t
  let t ← take [.word "await",.word "assert",.dot,.word "throwsAsync",.lp,.word "CatchError",
    .comma,.word "function",.lp,.rp,.lc,.word "return"] (← start t)
  let t ← member owner (← sameLine t)
  let t ← take [.dot,.word "call",.lp,.word "obj",.rp,.semi,.rc,.comma] t
  let (_,t) ← text t
  let (count,t) ← assertVal name (← take [.rp,.semi] t)
  let [] ← take [.rc,.rp,.semi] t | none
  return .call p [count]

theorem guarded_async (a b : Nat) (first : Bool) (t : Tokens) :
    asyncFn (⟨.word "async",a,first⟩ :: ⟨.word "function",b,true⟩ :: t) = none := rfl

theorem guarded_return (k : Lex.Kind) (pos : Nat) (t : Tokens) :
    sameLine (⟨k,pos,true⟩::t) = none := rfl

end Read

def parse (t : Tokens) : Option Program :=
  if let some u := Read.prototype t then
    Read.surface u <|> Read.rejection u
  else Read.success t

end JsProof.Test262.AsyncDispose

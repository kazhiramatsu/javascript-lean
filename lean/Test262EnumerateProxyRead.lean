import ObjectEnumerateProxy
import Test262Enumerate
import Test262ProxyEffectsOperate

/-!
A live proxy with an ordinary target and a single ownKeys method. The
trap body can return a dense array of local values or raise a fresh
Test262Error. The final assertion distinguishes the exception class.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.EnumerateProxy
open Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open JsProof.Test262.Enumerate (API Input Atom Command World Context Trace)
abbrev Tokens := Runtime.Tokens
def lexAll := Test262.Enumerate.lexAll

inductive Body where
  | labels (values : List Atom)
  | fail
  deriving Repr, Lean.ToExpr

inductive Check where
  | typeError
  | raised
  | length (x : String) (expected : Atom)
  | compare (expected : Input)
  deriving Repr, Lean.ToExpr

structure Program where
  setup : List Command
  receiver : String
  target : Input
  body : Body
  prevent : Option String
  method : API
  expected : Check
  deriving Repr, Lean.ToExpr

namespace Read
open ProtoRealm.Read (take name Reader)
open ProxyCall.Read (init assertionEnd)
open ProxyOrigin.Read (sameLine)

def simple : Input → Bool
  | .symbol | .simple _ => true
  | .record fields => fields.all fun entry => match entry.2 with
    | .data _ => true
    | _ => false
  | _ => false

def allowed : Command → Bool
  | .bind _ arg => simple arg
  | .define _ _ patch => patch.getter.isNone && !patch.setter
  | .set .. | .erase .. => true
  | _ => false

def setup : Nat → Reader (List Command)
  | 0,_ => none
  | fuel+1,t => do
    if let some (_,tail) := init t then
      if (take [.word "new",.word "Proxy",.lp] tail).isSome then return ([],t)
    let (c,t) ← Test262.Enumerate.Read.command t
    guard (allowed c)
    let (cs,t) ← setup fuel t
    return (c::cs,t)

def body (t : Tokens) : Option (Body × Tokens) := do
  if let some t := take [.word "throw"] t then
    sameLine t
    return (.fail,← take [.word "new",.word "Test262Error",.lp,.rp,.semi] t)
  let t ← take [.word "return"] t
  sameLine t
  let (.array slots,t) ← Test262.Enumerate.Read.input t | none
  let values ← slots.mapM id
  return (.labels values,← take [.semi] t)

def close (t : Tokens) : Option (Option String × Tokens) := do
  if let some t := take [.word "Object",.dot,.word "preventExtensions",.lp] t then
    let (x,t) ← name t
    return (some x,← take [.rp,.semi] t)
  return (none,t)

def query (x : String) (t : Tokens) : Option (API × Tokens) := do
  let (api,t) ← Test262.Enumerate.Read.method t
  return (api,← take [.lp,.word x,.rp] t)

def check (x : String) (t : Tokens) : Option (API × Check) := do
  if let some t := take [.word "assert",.dot,.word "throws",.lp] t then
    let (kind,t) ← match take [.word "TypeError"] t with
      | some t => some (Check.typeError,t)
      | none => do pure (Check.raised,← take [.word "Test262Error"] t)
    let (m,t) ← query x (← take [.comma,.word "function",.lp,.rp,.lc] t)
    let [] ← assertionEnd (← take [.semi,.rc] t) | none
    return (m,kind)
  if let some t := take [.word "assert",.dot,.word "compareArray",.lp] t then
    let (m,t) ← query x t
    let (rhs,t) ← Test262.Enumerate.Read.input (← take [.comma] t)
    let .array _ := rhs | none
    let [] ← assertionEnd t | none
    return (m,.compare rhs)
  let (y,t) ← init t
  let (m,t) ← query x t
  let t ← take [.semi,.word "assert",.dot,.word "sameValue",.lp,
    .word y,.dot,.word "length",.comma] t
  let (expected,t) ← Test262.Enumerate.Read.atom t
  let [] ← assertionEnd t | none
  return (m,.length y expected)
end Read

def parse (ts : Tokens) : Option Program := do
  let (setup,t) ← Read.setup (ts.length+1) ts
  let (receiver,t) ← ProxyCall.Read.init t
  let t ← ProtoRealm.Read.take [.word "new",.word "Proxy",.lp] t
  let (target,t) ← Test262.Enumerate.Read.input t
  guard (Read.simple target)
  let t ← ProtoRealm.Read.take [.comma,.lc,.word "ownKeys",.colon,
    .word "function",.lp,.rp,.lc] t
  let (body,t) ← Read.body t
  let t ← ProtoRealm.Read.take [.rc] t
  let t ← ProtoRealm.Read.take [.rc,.rp,.semi] ((ProtoRealm.Read.take [.comma] t).getD t)
  let (prevent,t) ← Read.close t
  let (method,expected) ← Read.check receiver t
  return ⟨setup,receiver,target,body,prevent,method,expected⟩
end JsProof.Test262.EnumerateProxy

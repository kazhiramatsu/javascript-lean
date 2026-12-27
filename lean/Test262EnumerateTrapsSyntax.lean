import ObjectEnumerateProxy
import Test262Enumerate

/-!
Nested live proxies over an ordinary data object or an empty array.
An active lookup checks the method name and forwards the method. A
passive lookup records the requested name and returns undefined.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.EnumerateTraps
open Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open JsProof.Test262.Enumerate (API Input)
open Values (Text)
abbrev Tokens := Runtime.Tokens
def lexAll := Test262.Enumerate.lexAll

structure Messages where
  initial : Text
  ownKeys : Text
  descriptor : Text
  read : Text
  deriving Repr, Lean.ToExpr

inductive Program where
  | logging (target : Input) (words : Messages) (api : API) (expected : Text)
  | missing (expected : List Text)
  deriving Repr, Lean.ToExpr

def Program.active : Program → Bool
  | .logging .. => true
  | .missing _ => false

def Program.method : Program → API
  | .logging _ _ api _ => api
  | .missing _ => .enumerable .keys

def Program.inputs : Program → Input
  | .logging obj .. => obj
  | .missing _ => .array []

namespace Read
open ProtoRealm.Read (take Reader)
open ProxyCall.Read (assertionEnd name init)
open ProxyOrigin.Read (sameLine)

def text : Reader Text
  | ⟨.str s,_⟩ :: rest => some (s,rest)
  | _ => none

def target (t : Tokens) : Option (Input × Tokens) := do
  let (arg,t) ← Test262.Enumerate.Read.input t
  let .record fields := arg | none
  guard (fields.all fun field => match field with
    | (.plain (.string _),.data (.literal (.primitive _))) => true
    | _ => false)
  return (arg,t)

def names : Nat → Reader (List Text)
  | 0,_ => none
  | fuel+1,t => do
    if let some t := take [.rb] t then return ([],t)
    let (k,t) ← text t
    if let some t := take [.rb] t then return ([k],t)
    let (ks,t) ← names fuel (← take [.comma] t)
    return (k::ks,t)

def same (x y : String) (t : Tokens) : Option Tokens := do
  assertionEnd (← take [.word "assert",.dot,.word "sameValue",.lp,.word x,.comma,.word y] t)

def three (t : Tokens) : Option (String × String × String × Tokens) := do
  let (a,t) ← name t
  let (b,t) ← name (← take [.comma] t)
  let (c,t) ← name (← take [.comma] t)
  guard (a != b && a != c && b != c)
  return (a,b,c,← take [.rp,.lc] t)

def hide (globals locals : List String) : Bool :=
  locals.all (fun x => !globals.contains x)

def passive (log : String) (t : Tokens) : Option Program := do
  let t ← take [.lb,.rb,.semi,.word "Object",.dot,.word "keys",.lp,.word "new",.word "Proxy",
    .lp,.lb,.rb,.comma,.word "new",.word "Proxy",.lp,.lc,.rc,.comma,.lc,.word "get",.lp] t
  let (a,k,b,t) ← three t
  guard (hide [log] [a,k,b])
  let t ← take [.word log,.dot,.word "push",.lp,.word k,.rp,.semi,.rc,.rc,.rp,.rp,.rp,.semi,
    .word "assert",.dot,.word "compareArray",.lp,.lb] t
  let (expected,t) ← names (t.length+1) t
  let [] ← assertionEnd (← take [.comma,.word log] t) | none
  return .missing expected

def outerGet (log obj : String) (t : Tokens) : Option (Text × String × Tokens) := do
  let (a,k,r,t) ← three (← take [.word "get",.colon,.word "function",.lp] t)
  let t ← same a obj t
  let (proxy,t) ← name (← take [.word "assert",.dot,.word "sameValue",.lp,.word r,.comma] t)
  guard (hide [log,obj,proxy] [a,k,r])
  let (msg,t) ← text (← take [.word log,.addEq] (← assertionEnd t))
  let t ← take [.plus,.word k,.semi,.word "return"] t
  sameLine t
  return (msg,proxy,← take [.word a,.lb,.word k,.rb,.semi,.rc,.comma] t)

def outerOwn (log obj : String) (t : Tokens) : Option (Text × Tokens) := do
  let (a,t) ← name (← take [.word "getOwnPropertyDescriptor",.colon,.word "function",.lp] t)
  let (k,t) ← name (← take [.comma] t)
  guard (a != k && hide [log,obj] [a,k])
  let t ← same a obj (← take [.rp,.lc] t)
  let (msg,t) ← text (← take [.word log,.addEq] t)
  let t ← take [.plus,.word k,.semi,.word "return"] t
  sameLine t
  return (msg,← take [.word "Object",.dot,.word "getOwnPropertyDescriptor",
    .lp,.word a,.comma,.word k,.rp,.semi,.rc,.comma] t)

def outerKeys (log obj : String) (t : Tokens) : Option (Text × Tokens) := do
  let (a,t) ← name (← take [.word "ownKeys",.colon,.word "function",.lp] t)
  guard (hide [log,obj] [a])
  let t ← same a obj (← take [.rp,.lc] t)
  let (msg,t) ← text (← take [.word log,.addEq] t)
  let t ← take [.semi,.word "return"] t
  sameLine t
  return (msg,← take [.word "Object",.dot,.word "getOwnPropertyNames",
    .lp,.word a,.rp,.semi,.rc,.rc,.rp,.semi] t)

def checker (t : Tokens) : Option Tokens := do
  let (a,k,_,t) ← three (← take [.word "allowProxyTraps",.lp,.lc,.word "get",.colon,
    .word "function",.lp] t)
  let (_,t) ← text (← take [.word "assert",.lp,.word k,.word "in",.word a,.comma] t)
  let t ← take [.plus,.word k,.rp,.semi,.word "return"] t
  sameLine t
  take [.word a,.lb,.word k,.rb,.semi,.rc,.rc,.rp,.semi] t
end Read
end JsProof.Test262.EnumerateTraps

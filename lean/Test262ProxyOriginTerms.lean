import Test262ProxyOriginSyntax

/-!
Parse data descriptors, ordinary targets and a single named handler method.
Parameters always bind distinct identifiers. A restricted production cannot cross a newline.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyOrigin
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Read
open ProtoRealm.Read (take word name Reader supplied)

def sameLine (ts : Tokens) : Option Unit :=
  guard (ts.head?.any (fun t => !t.line))

def stringKey : Reader Key
  | ⟨.str s,_⟩ :: ts => some (.string s,ts)
  | _ => none

def literal (ts : Tokens) : Option (V × Tokens) := do
  let (.literal v,t) ← supplied ts | none
  return (.primitive v.value,t)

-- A Symbol expression here creates a fresh symbol. The only comparison
-- to a different symbol in this grammar can be a get result against a
-- target's stored value. Reserve zero for the trap result.
def primitive (symbol : Nat) (ts : Tokens) : Option (V × Tokens) := do
  if let some t := take [.word "Symbol",.lp,.rp] ts then return (.symbol symbol,t)
  literal ts

def putField (d : Fields) (x : String) (v : V) : Option Fields := do
  if x == "value" then
    guard d.value.isNone
    return { d with value := some v }
  let .primitive (.flag b) := v | none
  match x with
  | "writable" => guard d.writable.isNone; return { d with writable := some b }
  | "configurable" => guard d.configurable.isNone; return { d with configurable := some b }
  | "enumerable" => guard d.enumerable.isNone; return { d with enumerable := some b }
  | _ => none

def fields : Nat → Fields → Reader Fields
  | 0,_,_ => none
  | fuel+1,d,ts => do
    if let some tail := take [.rc] ts then return (d,tail)
    let (x,t) ← word ts
    let (v,t) ← literal (← take [.colon] t)
    let d ← putField d x v
    if let some tail := take [.rc] t then return (d,tail)
    fields fuel d (← take [.comma] t)

def descriptor (ts : Tokens) : Option (Fields × Tokens) := do
  fields 5 {} (← take [.lc] ts)

def properties : Nat → List (Key × V) → Reader (List (Key × V))
  | 0,_,_ => none
  | fuel+1,prior,ts => do
    if let some tail := take [.rc] ts then return (prior,tail)
    let (x,t) ← word ts
    guard (x != "__proto__" && !(prior.any (fun p => decide (p.1 = key x))))
    let (v,t) ← primitive (prior.length + 1) (← take [.colon] t)
    let more := prior ++ [(key x,v)]
    if let some tail := take [.rc] t then return (more,tail)
    properties fuel more (← take [.comma] t)

def raiseTest (ts : Tokens) : Option Tokens := do
  let t ← take [.word "throw"] ts
  sameLine t
  let t ← take [.word "new",.word "Test262Error",.lp] t
  match t with
  | ⟨.str _,_⟩ :: rest => take [.rp,.semi,.rc] rest
  | rest => take [.rp,.semi,.rc] rest

def target (ts : Tokens) : Option (Target × Tokens) := do
  if let some t := take [.lc] ts then
    let (ps,tail) ← properties 9 [] t
    return (.ordinary false ps,tail)
  if let some tail := take [.word "Object",.dot,.word "create",.lp,.word "null",.rp] ts then
    return (.ordinary true [],tail)
  let t ← take [.word "function",.lp,.rp,.lc] ts
  if let some tail := take [.rc] t then return (.callable .empty,tail)
  if let some tail := raiseTest t then return (.callable .raises,tail)
  let ⟨.str _,false⟩ :: rest ← take [.word "throw"] t | none
  return (.callable .throwsString,← take [.semi,.rc] rest)

def params : Nat → List String → Reader (List String)
  | 0,_,_ => none
  | fuel+1,xs,ts => do
    if let some rest := take [.rp,.lc] ts then return (xs,rest)
    let (x,t) ← name ts
    guard (!(xs.contains x))
    let next := xs ++ [x]
    if let some rest := take [.rp,.lc] t then return (next,rest)
    params fuel next (← take [.comma] t)

def formal : List String → String → Option Nat
  | [],_ => none
  | y::ys,x => if y == x then some 0 else (formal ys x).map Nat.succ

def returnExpr (xs : List String) (t : Tokens) : Option (Body × Tokens) := do
  if let some rest := take [.semi,.rc] t then return (.returns .undef,rest)
  sameLine t
  if let some (v,tail) := primitive 0 t then
    return (.returns v,← take [.semi,.rc] tail)
  let (x,t) ← name t
  let i ← formal xs x
  if let some rest := take [.semi,.rc] t then return (.actual i,rest)
  let (y,t) ← name (← take [.lb] t)
  guard (i == 0 && formal xs y == some 1)
  return (.targetProperty,← take [.rb,.semi,.rc] t)

def body (capture : Option String) (xs : List String) (ts : Tokens) : Option (Body × Tokens) := do
  if let some tail := take [.rc] ts then return (.returns .undef,tail)
  if let some tail := raiseTest ts then return (.raises,tail)
  if let some t := take [.word "return"] ts then returnExpr xs t
  else
    let some x := capture | none
    guard (!(xs.contains x))
    let (v,t) ← name (← take [.word x,.eq] ts)
    let i ← formal xs v
    let t ← take [.semi,.word "return"] t
    sameLine t
    return (.capture i,← take [.word x,.semi,.rc] t)

def handler (capture : Option String) (ts : Tokens) : Option (Handler × Tokens) := do
  let t ← take [.lc] ts
  if let some tail := take [.rc] t then return (.empty,tail)
  let (x,t) ← word t
  let m ← Method.ofName x
  let t ← take [.colon] t
  if let some rest := take [.lc,.rc,.rc] t then return (.data m,rest)
  let (xs,t) ← params 6 [] (← take [.word "function",.lp] t)
  let (b,t) ← body capture xs t
  let rest := (take [.comma] t).getD t
  return (.method m b,← take [.rc] rest)
end Read
end JsProof.Test262.ProxyOrigin

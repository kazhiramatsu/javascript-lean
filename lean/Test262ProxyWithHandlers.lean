import Test262ProxyWithTerms

/-!
Read has captures and conditional replies. The logging methods have
independently decoded titles, parameters and exact forwarding calls
on Reflect, including the original receiver.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyWith
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def Method.arity : Method → Nat
  | .has | .own => 2
  | .get | .define => 3
  | .set => 4

namespace Read
open ProtoRealm.Read (take word Reader)
open ProxyCall.Read (name allowed)
open ProxyOrigin.Read (sameLine literal)

def capture (params : List String) (ts : Tokens) : Option ((String × Capture) × Tokens) := do
  let (sink,t) ← name ts
  guard (!params.contains sink)
  let (x,t) ← word (← take [.eq] t)
  let c ← if x == "this" then some Capture.handler else
    match ProxyOrigin.Read.formal params x with
    | some 0 => some .target
    | some 1 => some .prop
    | _ => none
  return ((sink,c),← take [.semi] t)

def captures (params : List String) : Nat → List (String × Capture) → Tokens →
    List (String × Capture) × Tokens
  | 0,acc,t => (acc,t)
  | n+1,acc,t =>
    match capture params t with
    | none => (acc,t)
    | some (c,t) => captures params n (acc ++ [c]) t

def outcome (ts : Tokens) : Option (Outcome × Tokens) := do
  if let some tail := ProxyOrigin.Read.raiseTest ts then return (.raises,tail)
  let t ← take [.word "return"] ts
  sameLine t
  let (v,t) ← literal t
  return (.returns v,← take [.semi,.rc] t)

def custom (ts : Tokens) : Option (Handler × Tokens) := do
  let t ← take [.lc,.word "has",.colon] ts
  if let some rest := take [.lc,.rc,.rc] t then return (.invalid,rest)
  let (params,t) ← ProxyOrigin.Read.params 5 [] (← take [.word "function",.lp] t)
  guard (params.all allowed)
  let (save,t) := captures params 8 [] t
  if let some rest := take [.word "if",.lp] t then
    let (x,t) ← name rest
    guard (ProxyOrigin.Read.formal params x == some 1)
    let (pos,t) ← match t with
      | ⟨.same,_⟩::rest => some (true,rest)
      | ⟨.word "!==",_⟩::rest => some (false,rest)
      | _ => none
    let (k,t) ← string t
    let (reply,t) ← outcome (← take [.rp,.lc] t)
    return (.custom ⟨save,some (pos,k),reply⟩,← take [.rc,.rc] t)
  let (reply,t) ← outcome t
  return (.custom ⟨save,none,reply⟩,← take [.rc] t)

def reflected : List String → Tokens → Option Tokens
  | [],_ => none
  | [x],ts => take [.word x,.rp,.semi,.rc] ts
  | x::xs,ts => do reflected xs (← take [.word x,.comma] ts)

def logMethod (ts : Tokens) : Option (LogMethod × Tokens) := do
  let (key,t) ← word ts
  let m ← [Method.has,.get,.set,.own,.define].find? (fun m => m.name == key)
  let (params,t) ← ProxyOrigin.Read.params 6 [] (← take [.lp] t)
  guard (params.length == m.arity && params.all allowed)
  let _::pk::_ := params | none
  let (x,t) ← name t
  guard (!params.contains x)
  let (title,t) ← string (← take [.dot,.word "push",.lp] t)
  let t ← take [.plus,.word "String",.lp,.word pk,.rp,.rp,.semi,.word "return"] t
  sameLine t
  let t ← reflected params (← take [.word "Reflect",.dot,.word key,.lp] t)
  return (⟨m,x,title⟩,t)

def methods : Nat → List LogMethod → Reader (List LogMethod)
  | 0,_,_ => none
  | n+1,logs,ts => do
    if let some rest := take [.rc,.rp] ts then return (logs,rest)
    let (m,t) ← logMethod ts
    guard (!(logs.any fun a => decide (a.method = m.method)))
    if let some rest := take [.rc,.rp] t then return (m::logs,rest)
    methods n (m::logs) (← take [.comma] t)

def handler (ts : Tokens) : Option (Handler × Tokens) := do
  if let some rest := take [.lc,.rc] ts then return (.empty,rest)
  if let some t := take [.word "allowProxyTraps",.lp,.lc] ts then
    let (logs,t) ← methods 6 [] t
    return (.reflect logs,t)
  custom ts

def registration (ts : Tokens) : Option (Registration × Tokens) := do
  if let some (h,t) := handler ts then return (.inline h,t)
  let (x,t) ← name ts
  return (.use x,t)

def init (ts : Tokens) : Option (Init × Tokens) := do
  if let some rest := take [.lb,.rb] ts then return (.array,rest)
  if let some rest := take [.word "Object",.dot,.word "create",.lp,.word "Array",
      .dot,.word "prototype",.rp] ts then return (.arrayChild,rest)
  let ctor := take [.word "new",.word "Proxy",.lp] ts
  let factory := take [.word "Proxy",.dot,.word "revocable",.lp] ts
  if let some t := ctor.orElse (fun _ => factory) then
    let (a,t) ← source t
    let (h,t) ← registration (← take [.comma] t)
    return (.proxy factory.isSome a h,← take [.rp] t)
  if let some (obj,t) := objectLiteral ts then return (.literal obj,t)
  if let some (h,t) := handler ts then return (.handler h,t)
  let (a,t) ← atom ts
  return (.atom a,t)
end Read
end JsProof.Test262.ProxyWith

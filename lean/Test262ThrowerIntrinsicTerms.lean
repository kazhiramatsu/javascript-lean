import Test262ThrowerIntrinsicRun

/-! A strict directive must be spelled literally. An escaped lookalike
would silently change the arguments mapping in sloppy mode. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.ThrowerIntrinsic
open BoundInvocation (Reader Input distinct)
open JsProof.Test262.Runtime (Tokens)
open PrototypeGuards (consume)
open PrototypeGlobals (finish)

def lexAll (body : String) : Result Tokens :=
  if (bytes body).contains '\\' then reject "syntax" "escaped thrower directive"
  else ProxyCreate.lexAll body

def start : Reader String
  | .word "var" :: .word x :: .eq :: ts => do
    guard (BoundInvocation.identifier x)
    let tail ← consume [.word "Object",.dot,.word "getOwnPropertyDescriptor",.lp,
      .word "function",.lp,.rp,.lc,.str (Assignments.ascii "use strict"),.semi,
      .word "return",.word "arguments",.semi,.rc,.lp,.rp,.comma,
      .str (Assignments.ascii "callee"),.rp,.dot,.word "get",.semi] ts
    return (x,tail)
  | _ => none

def reference (x : Option String) : Reader Subject
  | .word id :: ts => do
    match x with
    | some name =>
      guard (id == name)
      return (.thrower,ts)
    | none =>
      match id,ts with
      | "Object",_ => return (.object,ts)
      | "Function",.dot :: .word "prototype" :: rest => return (.prototype,rest)
      | "Function",_ => return (.function,ts)
      | _,_ => none
  | _ => none

def index (arr field : String) : Reader String
  | .word "var" :: .word out :: .eq :: ts => do
    let rest ← consume [.word arr,.dot,.word "indexOf",.lp,
      .str (Assignments.ascii field),.rp,.semi] ts
    return (out,rest)
  | _ => none

def propertyOrder (x : Option String) : Input → Option Program
  | .word "var" :: .word arr :: .eq :: .word "Object" :: .dot ::
    .word "getOwnPropertyNames" :: .lp :: ts => do
    let (s,.rp :: .semi :: more) ← reference x ts | none
    let (a,ys) ← index arr "length" more
    let (b,zs) ← index arr "name" ys
    guard (distinct (arr :: a :: b :: x.toList))
    let .number gap :: rest ← consume [.word "assert",.lp,.word a,ProxyCreate.ge,
      .number 0,.both,.word b,.same,.word a,.plus] zs | none
    guard (gap ≤ 9007199254740991)
    let [] ← finish rest | none
    return .indices s gap
  | _ => none

def comparison (x d side : String) : Reader Bool
  | .word "assert" :: .dot :: .word op :: .lp :: ts => do
    guard (op == "sameValue" || op == "notSameValue")
    let rest ← consume [.word x,.comma,.word d,.dot,.word side] ts
    return (op == "sameValue",← finish rest)
  | _ => none

def functionBody (x f : String) : Reader Bool
  | .rp :: .lc :: .str directive :: .semi :: ts => do
    guard (directive == Assignments.ascii "use strict")
    return (true,ts)
  | .word arg :: .eq :: .number 0 :: .rp :: .lc :: ts => do
    guard (distinct [arg,x,f])
    return (false,ts)
  | _ => none

def second (x f : String) (ts : Input) : Option Program := do
  let (simple,body) ← functionBody x f ts
  let .word d :: .eq :: more ← consume [.word "return",.word "arguments",.semi,.rc,
    .word "var"] body | none
  guard (distinct [x,f,d])
  let rest ← consume [.word "Object",.dot,.word "getOwnPropertyDescriptor",.lp,
    .word f,.lp,.rp,.comma,.str (Assignments.ascii "callee"),.rp,.semi] more
  let (g,tail) ← comparison x d "get" rest
  let (s,[]) ← comparison x d "set" tail | none
  return .unmapped simple g s

end JsProof.Test262.ThrowerIntrinsic

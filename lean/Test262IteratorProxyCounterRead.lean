import Test262IteratorProxyCounterLex

/-! Checked class syntax, closed callbacks and complete Script
consumption with distinct bindings for all observable variables. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.IteratorProxyCounter
open JsProof.Test262.Runtime (Tokens)
open BoundInvocation (Input Reader distinct scalar)
open PrototypeGuards (consume lines)
open IteratorPlan (Method)
open IteratorEager (FunctionBody lambda)

structure Counter where
  cls : String
  initial : Nat
  limit : Nat

def declaration : Reader Counter
  | .word "class" :: .word cls :: ts => do
    let .number initial :: t ← consume [.word "extends",.word "Iterator",.lc,.word "value",.eq] ts
      | none
    let t ← consume [.semi,.word "next",.lp,.rp,.lc,.word "const",.word "value",.eq,
      .word "this",.dot,.word "value",.semi] t
    let .number limit :: t ← consume [.word "if",.lp,.word "value",.word "<"] t | none
    guard (limit ≤ 8 && initial ≤ 8)
    let t ← consume [.rp,.lc,.word "this",.dot,.word "value",.eq,.word "value",.plus,.number 1,
      .semi,.word "return",.lc,.word "done",.colon,.word "false",.comma,.word "value",.rc,.semi,
      .rc,.word "return",.lc,.word "done",.colon,.word "true",.rc,.semi,.rc,.rc] t
    return (⟨cls,initial,limit⟩,t)
  | _ => none

def names (xs : List String) :=
  distinct xs && !xs.any (fun x => ["Proxy","Reflect","Iterator","assert"].contains x)

def validBody (m : Method) (f : FunctionBody) : Bool :=
  match m,f with
  | .forEach,.identity => true
  | _,_ => f.supports m && !f.records

def applied (i : String) : Reader (Method × FunctionBody)
  | .word v :: .dot :: .word name :: .lp :: ts => do
    guard (i == v)
    let m ← Method.ofName name
    let (f,.rp :: t) ← lambda none ts | none
    guard (validBody m f)
    return ((m,f),t)
  | _ => none

def invocation (globals : List String) (i : String) :
    Reader (Method × FunctionBody × Option Values.Datum)
  | .word "const" :: .word name :: .eq :: ts => do
    guard (names (name :: globals))
    let t ← consume [.word i,.dot,.word "toArray",.lp,.rp,.semi] ts
    return ((.toArray,.identity,none),t)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: ts => do
    let ((m,f),.comma :: t) ← applied i ts | none
    let (d,t) ← scalar t
    return ((m,f,some d),← PrototypeGlobals.finish t)
  | ts => do
    let ((m,f),.semi :: t) ← applied i ts | none
    return ((m,f,none),t)

def decode (ts : Input) : Option Program := do
  let (n,t) ← IteratorTrap.forwarding ts
  let (q,t) ← declaration t
  let (i,t) ← IteratorTrap.constructor n q.cls t
  let globals := [n.log,n.handler,q.cls,i]
  guard (names globals && names [n.key,n.receiver,n.args])
  let ((m,f,d),t) ← invocation globals i t
  let .str sep :: .rp :: .comma :: .str expected :: t ←
    consume [.word "assert",.dot,.word "sameValue",.lp,.word n.log,.dot,.word "join",.lp] t
    | none
  let [] ← PrototypeGlobals.finish t | none
  return ⟨q.initial,q.limit,m,f,d,sep,expected⟩

def parse (ts : Tokens) : Option Program := do
  guard (lines ts && IteratorInputs.arrows ts)
  decode (ts.map Runtime.Token.lexeme)

theorem parsed {ts : Tokens} {p : Program} (ok : parse ts = some p) :
    (lines ts && IteratorInputs.arrows ts) = true ∧ decode (ts.map Runtime.Token.lexeme) = some p :=
  DescriptorScripts.guard_then.mp ok

end JsProof.Test262.IteratorProxyCounter

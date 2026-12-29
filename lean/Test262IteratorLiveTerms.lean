import Test262IteratorLiveRun

/-! Parameter shorthand must refer to an actual formal. The argument
assertion belongs to an ordinary method. Arrow bodies capture neither
a surrounding arguments binding nor an implicit receiver. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.IteratorLive
open Values
open BoundInvocation (Input Reader scalar distinct)
open PrototypeGuards (consume bool)
open PrototypeGlobals (finish)
open IteratorEager (assertion)

def endObject : Input → Option Input
  | .rc :: t | .comma :: .rc :: t => some t
  | _ => none

def objectBody (formal : Option Datum) (ts : Input) : Option (Reply × Input) := do
  let .word b :: .comma :: .word "value" :: tail ← consume [.lc,.word "done",.colon] ts | none
  let done ← bool b
  if let .colon :: rest := tail then
    let (v,t) ← scalar rest
    return (.plain ⟨done,v⟩,← endObject t)
  let some fallback := formal | none
  return (.parameter done fallback,← endObject tail)

def constant (ts : Input) : Option (IteratorFrom.ObjectResult × Input) := do
  let (.plain x,.semi :: t) ← objectBody none (← consume [.word "return"] ts) | none
  return (x,t)

def answerBody (formal : Option Datum) : Reader Reply
  | .word "if" :: ts => do
    let (yes,t) ← constant (← consume [.lp,.word "this",.dot,.word "closed",.rp] ts)
    let (no,t) ← constant t
    return (.branch yes no,t)
  | .word "return" :: ts => do
    let (r,.semi :: tail) ← objectBody formal ts | none
    return (r,tail)
  | _ => none

def arity : Reader (Option Nat)
  | .word "assert" :: ts => do
    let .number n :: tail ← consume [.dot,.word "sameValue",.lp,.word "arguments",
      .dot,.word "length",.comma] ts | none
    return (some n,← finish tail)
  | ts => some (none,ts)

def methodBody (ts : Input) : Option (Body × Input) := do
  let (formal,t) ← match ts with
    | .lp :: .rp :: .lc :: rest => some (none,rest)
    | .lp :: .word "value" :: .rp :: .lc :: rest => some (some Datum.undef,rest)
    | _ => none
  let (n,t) ← arity t
  let (set,t) ← match t with
    | .word "this" :: .dot :: .word "closed" :: .eq :: .word b :: .semi :: rest => do
      some (some (← bool b),rest)
    | _ => some (none,t)
  let (answer,.rc :: tail) ← answerBody formal t | none
  return (⟨answer,n,set⟩,tail)

def arrow (ts : Input) : Option (Body × Input) := do
  let (formal,t) ← match ts with
    | .lp :: .rp :: .arrow :: rest => some (none,rest)
    | .lp :: .word "value" :: .eq :: tail => do
      let (d,.rp :: .arrow :: rest) ← scalar tail | none
      some (some d,rest)
    | _ => none
  if let .lc :: rest := t then
    return (⟨.raise,none,none⟩,← IteratorClosure.throwBody "Error" rest)
  let (r,.rp :: tail) ← objectBody formal (← consume [.lp] t) | none
  return (⟨r,none,none⟩,tail)

def member (isClass : Bool) : Reader Body
  | .colon :: ts => if isClass then none else arrow ts
  | ts => methodBody ts

def definition (isClass : Bool) (ts : Input) : Option (Definition × Input) := do
  let (first,t) ← member isClass (← consume [.word "next"] ts)
  if let .rc :: tail := t then return (⟨isClass,first,none⟩,tail)
  let rest ← if isClass then some t else consume [.comma] t
  if let .rc :: tail := rest then return (⟨false,first,none⟩,tail)
  let (last,t) ← member isClass (← consume [.word "return"] rest)
  let tail ← if isClass then consume [.rc] t else endObject t
  return (⟨isClass,first,some last⟩,tail)

def declarations : Reader (Definition × String × List String)
  | .word "const" :: .word it :: .eq :: .lc :: ts => do
    guard (BoundInvocation.identifier it)
    let (spec,.semi :: tail) ← definition false ts | none
    return ((spec,it,[it]),tail)
  | .word "class" :: .word cls :: .lc :: ts => do
    let (spec,t) ← definition true ts
    let (it,t) ← IteratorClosure.declareIterator cls [] t
    return ((spec,it,[it,cls]),t)
  | _ => none

def conversion (it : String) (names : List String) (ts : Input) :
    Option ((String × Option Datum) × Input) := do
  let .word "const" :: .word w :: .eq :: .word "Iterator" :: .dot :: .word "from" :: t := ts | none
  guard (distinct (w :: names))
  let (self,t) ← match t with
    | .lp :: rest => some (none,rest)
    | .dot :: .word "call" :: .lp :: tail => do
      let (d,.comma :: rest) ← scalar tail | none
      some (some d,rest)
    | _ => none
  return ((w,self),← consume [.word it,.rp,.semi] t)

end JsProof.Test262.IteratorLive

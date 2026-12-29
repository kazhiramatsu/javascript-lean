import Test262IteratorLazyLoop

/-! Common syntax for arrays of lazy iterator operations and for-of
bindings. Each arrow must use its own formal as its receiver. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.IteratorLazy
open BoundInvocation (Input Reader distinct)
open IteratorPlan (Apply Method Argument Callback)
open PrototypeGuards (consume bool)

def param (ts : Input) : Option (String × Input) := do
  let ([x],u) ← IteratorClosure.parameters ts | none
  guard (BoundInvocation.identifier x)
  return (x,u)

def actionArg : Reader Argument
  | .number n :: rest => do
    guard (n ≤ 9007199254740991)
    return (.limit n,rest)
  | ts => do
    let (x,t) ← param ts
    match t with
    | .word "true" :: rest => return (.callable (.constant (.flag true)) none,rest)
    | .word y :: rest => do
      guard (x == y)
      return (.callable .identity none,rest)
    | .lb :: rest =>
      return (.callable .wrap none,← consume [.word x,.rb] rest)
    | _ => none

def actionItem (ts : Input) : Option (Apply × Input) := do
  let (x,t) ← param ts
  let .word name :: .lp :: t ← consume [.word x,.dot] t | none
  let m ← Method.ofName name
  guard m.suspends
  let (arg,u) ← actionArg t
  match m,arg with
  | .take,.limit _ | .drop,.limit _
  | .map,.callable _ _ | .filter,.callable _ _ | .flatMap,.callable _ _ =>
    return (⟨m,arg⟩,← consume [.rp] u)
  | _,_ => none

def actionItems : Nat → Reader (List Apply)
  | _,.rb :: .semi :: rest => some ([],rest)
  | 0,_ => none
  | n+1,ts => do
    let (q,t) ← actionItem ts
    if let .rb :: .semi :: tail := t then return ([q],tail)
    let (qs,tail) ← actionItems n (← consume [.comma] t)
    return (q :: qs,tail)

def declaration (scope : List String) (ts : Input) : Option ((String × List Apply) × Input) := do
  let .word "const" :: .word name :: .eq :: .lb :: t := ts | none
  guard (distinct (name::scope))
  let (q::qs,u) ← actionItems 10 t | none
  return ((name,q::qs),u)

def outer (scope : List String) (name : String) (ts : Input) : Option (String × Input) := do
  let .word x :: t ← consume [.word "for",.lp,.word "const"] ts | none
  guard (distinct (x::name::scope))
  return (x,← consume [.word "of",.word name,.rp,.lc] t)

def inner (scope : List String) (ts : Input) :
    Option (Option (String × List IteratorInputs.Atom) × Input) := do
  match ts with
  | .word "for" :: .lp :: .word "const" :: .word x :: t =>
    guard (distinct (x::scope))
    let (v::vs,u) ← IteratorPass.items 16 (← consume [.word "of",.lb] t) | none
    return (some (x,v::vs),← consume [.rp,.lc] u)
  | _ => return (none,ts)

def field (ts : Input) : Option (IteratorClosure.Field × Input) := do
  let .word x :: tail ← consume [.word "closed",.eq] ts | none
  let .word y :: tail ← consume [.semi,.word "return",.lp,.rp,.lc,.word "this",.dot,
    .word "closed",.eq] tail | none
  let t ← consume [.semi,.word "return",.lc,.word "done",.colon,.word "true",.rc,.semi,.rc,.rc] tail
  return (⟨← bool x,← bool y⟩,t)

def failure (err : Option String) : Reader Failure
  | .word x :: .rp :: .lc :: .word "return" :: .word y :: .semi :: .rc :: tail => do
    guard (BoundInvocation.identifier x && x == y)
    return (.echo,tail)
  | .rp :: .lc :: t => do
    let some cls := err | none
    match t with
    | .word "return" :: .lc :: .word "get" :: .word k :: .lp :: .rp :: .lc :: tail => do
      let tail ← IteratorClosure.throwBody cls tail
      let tail ← consume [.rc,.semi,.rc] tail
      match k with
      | "done" => return (.done,tail)
      | "value" => return (.value,tail)
      | _ => none
    | _ => return (.call,← IteratorClosure.throwBody cls t)
  | _ => none

end JsProof.Test262.IteratorLazy

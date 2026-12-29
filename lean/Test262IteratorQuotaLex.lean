import Test262IteratorQuotaRun

/-! Closed source literals, one-shot iterator class definitions and
lazy method applications. An optional return method must perform the
write to its receiver before returning the parsed iterator result. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
namespace JsProof.Test262.IteratorQuota
open BoundInvocation (Input Reader distinct scalar)
open JsProof.Test262.Runtime (Tokens)
open PrototypeGuards (consume bool)
open IteratorEager (arrayItems literal)

def piece (line : Bool) : Char → List Char → Option (Runtime.Lex.Part × List Char)
  | '>','=' :: t => some (.symbol (.word ">="),t)
  | '?','?' :: _ | '?','.' :: _ => none
  | '?',t => some (.symbol (.word "?"),t)
  | c,t => IteratorEager.piece line c t

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,c :: cs => do
    let (part,t) ← piece line c cs
    return part.emit line (← scan n part.after t)

def lexAll (s : String) : JsProof.Result Tokens := do
  let cs := bytes s
  let some ts := scan (cs.length+1) true cs | reject "syntax" "unsupported iterator quota token"
  return ts

def action : Reader Action
  | .dot :: .word "take" :: .lp :: .number n :: .rp :: .semi :: t =>
    some (.take n,t)
  | .dot :: .word "drop" :: .lp :: .number n :: .rp :: .semi :: t =>
    some (.drop n,t)
  | .dot :: .word "map" :: .lp :: t => do
    let (x,t) ← IteratorLazy.param t
    return (.map,← consume [.word x,.rp,.semi] t)
  | .dot :: .word "flatMap" :: .lp :: t => do
    let (x,t) ← IteratorLazy.param t
    if let .lb :: .rb :: .rp :: .semi :: u := t then return (.flatMap none,u)
    let .word y :: .word "%" :: .number n :: t := t | none
    guard (x == y)
    return (.flatMap (some n),← consume [.word "?",.lb,.rb,.colon,.lb,.word x,.rb,.rp,.semi] t)
  | _ => none

def dense : Reader Plan := fun ts => do
  let (vs,t) ← literal ts
  let (op,t) ← action t
  return (⟨.array vs,op⟩,t)

def body : Reader Body
  | .word "counter" :: .eq :: .number n :: .semi :: t => do
    let .number hi :: t ← consume [.word "next",.lp,.rp,.lc,.word "return",.lc,.word "done",
      .colon,.increment,.word "this",.dot,.word "counter",.word ">="] t | none
    return (.count n hi,← consume [.comma,.word "value",.colon,.word "undefined",.rc,.semi,.rc] t)
  | t => do
    let .word b :: t ← consume [.word "next",.lp,.rp,.lc,.word "return",.lc,.word "done",.colon] t
      | none
    let done ← bool b
    let (v,.rc :: .semi :: .rc :: u) ← scalar (← consume [.comma,.word "value",.colon] t) | none
    return (.constant done v,u)

def closing : Reader (Option Closing)
  | .rc :: rest => some (none,rest)
  | .word "closed" :: .eq :: .word b :: .semi :: .word "return" :: .lp :: t => do
    let initial ← bool b
    let (arg,t) := match t with
      | .word "value" :: u => (true,u)
      | _ => (false,t)
    let .word final :: t ← consume [.rp,.lc,.word "this",.dot,.word "closed",.eq] t | none
    let written ← bool final
    let t ← consume [.semi,.word "return",.lc,.word "done",.colon,.word "true"] t
    let t ← if arg then consume [.comma,.word "value"] t else some t
    return (some ⟨⟨initial,written⟩,arg⟩,← consume [.rc,.semi,.rc,.rc] t)
  | _ => none

def classDecl : Reader (String × Source) := fun ts => do
  let .word "class" :: .word cls :: t := ts | none
  guard (BoundInvocation.identifier cls)
  let (b,t) ← body (← consume [.word "extends",.word "Iterator",.lc] t)
  let (c,t) ← closing t
  return ((cls,.custom b c),t)

end JsProof.Test262.IteratorQuota

import Test262IteratorMappedRun

/-! Keep separate array literals distinct and bind both references
inside every mapper and counter. Only the explicitly read argument
length is admitted in the custom source method. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.IteratorMapped
open BoundInvocation (Input Reader distinct)
open PrototypeGuards (consume)
open JsProof.Test262.Runtime (Tokens)

def piece (line : Bool) : Char → List Char → Option (Runtime.Lex.Part × List Char)
  | '<','=' :: _ | '<','<' :: _ => none
  | '<',cs => some (.symbol (.word "<"),cs)
  | c,t => Runtime.Lex.read false line c t

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,c :: cs => do
    let (part,t) ← piece line c cs
    return part.emit line (← scan n part.after t)

def lexAll (s : String) : JsProof.Result Tokens := do
  let cs := bytes s
  let some ts := scan (cs.length+1) true cs | reject "syntax" "unsupported mapped iterator token"
  return ts

def declaration : Reader String
  | .word "const" :: .word x :: .eq :: t => do
    guard (BoundInvocation.identifier x)
    return (x,t)
  | _ => none

def mapper : Reader Action := fun ts => do
  let (x,t) ← IteratorLazy.param (← consume [.dot,.word "map",.lp] ts)
  match t with
  | .number n :: .star :: .word y :: .rp :: t => do guard (x == y); return (.multiply true n,t)
  | .word y :: .star :: .number n :: .rp :: t => do guard (x == y); return (.multiply false n,t)
  | .number n :: .plus :: .word y :: .rp :: t => do guard (x == y); return (.add true n,t)
  | .word y :: .plus :: .number n :: .rp :: t => do guard (x == y); return (.add false n,t)
  | .number n :: .rp :: t => return (.constant n,t)
  | .word y :: .rp :: t => do guard (x == y); return (.identity,t)
  | _ => none

def counterBody : Reader Source := fun t => do
  let .word x :: t ← consume [.word "Object",.dot,.word "setPrototypeOf",.lp,.lc,.word "next",
    .colon,.word "function",.lp] t | none
  guard (BoundInvocation.identifier x)
  let t ← IteratorEager.assertion (← consume [.rp,.lc] t)
  let .number stop :: t ← consume [.word "arguments",.dot,.word "length",.comma,.number 0,.rp,
    .semi,.word "if",.lp,.word "this",.dot,.word "value",.word "<"] t | none
  let .number first :: t ← consume [.rp,.word "return",.lc,.word "done",.colon,.word "false",
    .comma,.word "value",.colon,.word "this",.dot,.word "value",.increment,.rc,.semi,.word "return",
    .lc,.word "done",.colon,.word "true",.comma,.word "value",.colon,.word "undefined",.rc,.semi,
    .rc,.comma,.word "value",.colon] t | none
  return (.counter first stop,← consume [.comma,.rc,.comma,.word "Iterator",.dot,
    .word "prototype",.rp,.semi] t)

structure Scope where
  array : Option String
  first : Option String
  second : Option String

def fromMap (src : Source) (name : String) (named : Option String)
    (t : Input) : Option ((Plan × Scope) × Input) := do
  let (op,t) ← mapper t
  if let .semi :: t := t then return ((⟨src,op,none⟩,⟨named,some name,none⟩),t)
  let (next,.semi :: t) ← mapper t | none
  return ((⟨src,op,some (.chained,next)⟩,⟨named,none,some name⟩),t)

def fromSource (src : Source) (name : String) (t : Input) : Option ((Plan × Scope) × Input) := do
  let (x,t) ← declaration t
  guard (distinct [x,name])
  let t ← consume [.word name] t
  let (op,t) ← mapper t
  if let .semi :: t := t then
    if let .word "const" :: _ := t then
      let (y,.word z :: t) ← declaration t | none
      guard (distinct [x,y,name] && (z == name || z == x))
      let (next,.semi :: t) ← mapper t | none
      let link : Link := if z == name then .parallel else .chained
      return ((⟨src,op,some (link,next)⟩,⟨none,some x,some y⟩),t)
    return ((⟨src,op,none⟩,⟨none,some x,none⟩),t)
  let (next,.semi :: t) ← mapper t | none
  return ((⟨src,op,some (.chained,next)⟩,⟨none,none,some x⟩),t)

def values := consume [.dot,.word "values",.lp,.rp]

def openScript (ts : Input) : Option ((Plan × Scope) × Input) := do
  let (x,t) ← declaration ts
  if let .lb :: rest := t then
    let (xs,t) ← IteratorEager.arrayItems 12 rest
    if let .semi :: t := t then
      let (y,t) ← declaration t
      guard (distinct [x,y])
      if let .lb :: _ := t then
        let (ys,t) ← IteratorEager.literal t
        return ← fromMap (.separate xs ys) y (some x) t
      return ← fromMap (.named xs) y (some x) (← values (← consume [.word x] t))
    let t ← values t
    if let .semi :: t := t then return ← fromSource (.plain xs) x t
    return ← fromMap (.plain xs) x none t
  let (src,t) ← counterBody t
  fromSource src x t

end JsProof.Test262.IteratorMapped

import Test262IteratorProposalArraysSteps

set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.IteratorProposalArrays
open BoundInvocation (Reader Input distinct)
open PrototypeGuards (consume lines bool)
open PrototypeGlobals (finish)
open JsProof.Test262.Runtime (Tokens)
open IteratorProposalValidation (Argument expression numeric)

abbrev lexAll := BoundInvocation.lexAll

def getter (name : String) := consume [.word "get",.word name,.lp,.rp,.lc,
  .word "throw",.word "new",.word "Test262Error",.lp,.rp,.semi,.rc]

def numberOrValue : Reader Argument
  | .plus :: ts => numeric false ts
  | ts => expression ts

def value (names : List String) : Reader Expr := fun ts => do
  if let .word "Symbol" :: .lp :: .str description :: .rp :: t := ts then
    return (.symbol description,t)
  if let .lc :: t := ts then
    let .comma :: t ← getter "toString" t | none
    let t ← getter "valueOf" t
    let t := (consume [.comma] t).getD t
    return (.poisonous,← consume [.rc] t)
  if let some (v,t) := numberOrValue ts then return (.simple v,t)
  let .word x :: t := ts | none
  guard (names.contains x)
  return (.localRef x,t)

def elements (names : List String) : Nat → Reader (List Expr)
  | _,.rb :: ts => some ([],ts)
  | 0,_ => none
  | n+1,ts => do
    let (v,t) ← value names ts
    if let .rb :: rest := t then return ([v],rest)
    let (rest,t) ← elements names n (← consume [.comma] t)
    return (v::rest,t)

def declare (names : List String) : Reader Init := fun ts => do
  if let .lb :: t := ts then
    let (xs,t) ← elements names 16 t
    return (.array xs,t)
  let (e,t) ← value names ts
  return (.element e,t)

def prelude : Nat → List String → Input →
    Option (List Declaration × List String × Input)
  | 0,_,_ => none
  | n+1,names,.word "let" :: .word x :: .eq :: ts => do
    guard (distinct (x::names))
    let (e,.semi :: ts) ← declare names ts | none
    let (rest,available,tail) ← prelude n (x::names) ts
    return (⟨x,e⟩::rest,available,tail)
  | _+1,names,ts => some ([],names,ts)

def base (names : List String) : Reader Source
  | .lb :: ts => do
    let (items,t) ← elements names 16 ts
    return (.immediate items,t)
  | .word x :: ts => do
    guard (names.contains x)
    return (.localRef x,ts)
  | _ => none

def query (names : List String) : Reader Query := fun ts => do
  let (src,t) ← base names (← consume [.word "assert",.dot,.word "sameValue",.lp] ts)
  let (item,t) ← value names (← consume [.dot,.word "values",.lp,.rp,.dot,.word "includes",.lp] t)
  let (skip,t) ← match t with
    | .comma :: t => numberOrValue t
    | _ => some (.constant .undef,t)
  let .rp :: .comma :: .word expected :: t := t | none
  return (⟨src,item,skip,← bool expected⟩,← finish t)

def queries (names : List String) : Nat → Input → Option (List Query)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (q,t) ← query names t
    return q :: (← queries names n t)

def parse (ts : Tokens) : Option Program := do
  guard (lines ts)
  let (decls,names,t) ← prelude 6 [] (ts.map Runtime.Token.lexeme)
  let q::rest ← queries names 24 t | none
  return ⟨decls,q::rest⟩

end JsProof.Test262.IteratorProposalArrays

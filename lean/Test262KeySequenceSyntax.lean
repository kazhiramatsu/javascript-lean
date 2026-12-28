import Test262KeySequenceRun

set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.KeySequence
open KeyIteration (Request)
open BoundInvocation (Reader Input)
open FunctionGate (finalCall)
open JsProof.Test262.Runtime (Tokens)

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,'<'::rest => do
    guard (!rest.head?.any (fun c => c == '=' || c == '<' || c == '!'))
    return ⟨.word "#less",line⟩ :: (← scan n false rest)
  | n+1,line,c::cs => do
    let (p,tail) ← Runtime.Lex.read false line c cs
    let ts ← scan n p.after tail
    return p.emit line ts

def lexAll (s : String) : Result Tokens := do
  let cs := bytes s
  let some ts := scan (cs.length+1) true cs
    | reject "syntax" "unsupported object key observation"
  return ts

def field (r : Request) : Reader Expression
  | .word "typeof" :: .word x :: .lb :: .number n :: .rb :: ts => do
    guard (x == r.result)
    return (.typed n,ts)
  | .word x :: .lb :: .number n :: .rb :: .same :: .str v :: ts => do
    guard (x == r.result)
    return (.equalText n v,ts)
  | .word x :: .lb :: .number n :: .rb :: ts => do
    guard (x == r.result)
    return (.slot (NumberText.digits n),ts)
  | .word x :: .dot :: .word "hasOwnProperty" :: .lp :: .str k :: .rp :: rest => do
    if x == r.result then return (.own k,rest)
    guard (BoundInvocation.identifier x)
    return (.present x k,rest)
  | .word x :: .dot :: .word k :: rest => do
    if x == r.result then
      guard (k == "length")
      return (.slot (Assignments.ascii k),rest)
    guard (BoundInvocation.identifier x &&
      ["value","writable","enumerable","configurable","get","set"].contains k)
    return (.property x (Assignments.ascii k),rest)
  | .word x :: rest => do
    guard (BoundInvocation.identifier x && x != r.result)
    return (.localName x,rest)
  | _ => none

def single (r : Request) : Reader Statement
  | .word "var" :: .word name :: .eq :: .word "Object" :: .dot ::
    .word "getOwnPropertyDescriptor" :: .lp :: .word x :: .comma :: .str k ::
    .rp :: .semi :: ts => do
    guard (x == r.result)
    return (.descriptor name k,ts)
  | .word "var" :: .word name :: .eq :: .lp :: ts => do
    let (e,.rp :: .semi :: rest) ← field r ts | none
    return (.save name e,rest)
  | .word x :: .lb :: .number n :: .rb :: .eq :: .str v :: .semi :: rest => do
    guard (x == r.result)
    return (.update n v,rest)
  | .word "delete" :: .word x :: .lb :: .number n :: .rb :: .semi :: rest => do
    guard (x == r.result)
    return (.remove n,rest)
  | .word "assert" :: .lp :: ts => do
    let (e,rest) ← field r ts
    return (.truth e,← finalCall rest)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: ts => do
    let (e,.comma :: more) ← field r ts | none
    let (v,rest) ← KeyIteration.scalar more
    return (.equal e v,← finalCall rest)
  | _ => none

def Statement.part : Statement → List String
  | .descriptor x _ | .save x _ | .search x _ => [x]
  | _ => []

def Statement.claim : Statement → Bool
  | .truth _ | .equal .. => true
  | _ => false

end JsProof.Test262.KeySequence

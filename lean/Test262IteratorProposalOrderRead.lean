import Test262IteratorProposalOrderTerms

set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.IteratorProposalOrder
open BoundInvocation (Input Reader)
open PrototypeGuards (consume)
open PrototypeGlobals (finish)
open IteratorProposalValidation (lines)
open JsProof.Test262.Runtime (Tokens)

abbrev lexAll := BoundInvocation.lexAll

def declare : Reader String
  | .word "let" :: .word x :: .eq :: .lb :: .rb :: .semi :: t => do
    guard (BoundInvocation.identifier x)
    return (x,t)
  | _ => none

def primitive : Reader Command := fun ts => do
  let (err,t) ← assertion ts
  let (m,t) ← prepare t
  let (a,t) ← args m (← consume [.word "null"] t)
  return (.primitive a err,← finish (← consume [.rc] t))

def rest (name : String) : Nat → Input → Option Program
  | _,[] => some []
  | 0,_ => none
  | n+1,.word x :: .eq :: .lb :: .rb :: .semi :: t => do
    guard (name == x)
    return .reset :: (← rest name n t)
  | n+1,t => do
    let (q,t) ← trial name t
    return q :: (← rest name n t)

def decode (ts : Input) : Option Program := do
  if let some (log,t) := declare ts then
    let (a,t) ← primitive t
    let (.trial q)::qs ← rest log 12 t | none
    return .reset :: a :: .trial q :: qs
  let (a,t) ← primitive ts
  let (log,t) ← declare t
  let (.trial q)::qs ← rest log 12 t | none
  return a :: .reset :: .trial q :: qs

def parse (ts : Tokens) : Option Program := do
  guard (lines ts)
  decode (ts.map Runtime.Token.lexeme)

end JsProof.Test262.IteratorProposalOrder

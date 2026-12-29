import Test262IteratorProposalConstructRead
import Test262IteratorProposalGroupsTerms

set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.IteratorProposalGroups
open BoundInvocation (Reader Input distinct)
open PrototypeGuards (consume)
open JsProof.Test262.Runtime (Tokens)
open IteratorProposalConstruct (yieldLines)
open IteratorProposalValidation (lines)

def inputOf (fixed : Option (List Nat)) : Reader InputSequence
  | .number n :: .rp :: t => do guard fixed.isNone; return (.count n,t)
  | .rp :: t => do return (.explicit (← fixed),t)
  | _ => none

def optionOf (m : IteratorProposal.Method) : Reader ArrayScripts.Constant
  | .comma :: .word "undefined" :: t => do guard (decide (m = .windows)); return (.undef,t)
  | .comma :: .str s :: t => do guard (decide (m = .windows)); return (.text s,t)
  | t => some (.undef,t)

def query (f x : String) (fixed : Option (List Nat)) : Reader Query := fun ts => do
  let (src,t) ← inputOf fixed (← consume [.eq,.word "Array",.dot,.word "from",.lp,.word f,.lp] ts)
  let .dot :: .word name :: .lp :: .number size :: t := t | none
  let m ← IteratorProposal.ofName name
  guard (decide (m ≠ .includes))
  let (opt,t) ← optionOf m t
  let (a::as,t) ← assertions x 16 (← consume [.rp,.rp,.semi] t) | none
  return (⟨src,m,size,opt,a::as⟩,t)

def rest (f x : String) (fixed : Option (List Nat)) : Nat → Input → Option Program
  | _,[] => some []
  | n+1,.word y :: ts => do
    guard (x == y)
    let (q,t) ← query f x fixed ts
    return q::(← rest f x fixed n t)
  | _,_ => none

def decode (ts : Input) : Option Program := do
  let .word f :: .lp :: ts ← consume [.word "function",.star] ts | none
  let (fixed,.word "let" :: .word x :: t) ← body ts | none
  guard (distinct [f,x])
  let t ← match t with
    | .semi :: rest => consume [.word x] rest
    | t => some t
  let (q,t) ← query f x fixed t
  return q::(← rest f x fixed 4 t)

def parse (ts : Tokens) : Option Program := do
  guard (lines ts && yieldLines ts)
  decode (ts.map Runtime.Token.lexeme)

end JsProof.Test262.IteratorProposalGroups

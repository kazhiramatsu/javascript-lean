import Test262IteratorProposalInterleaveTerms

set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.IteratorProposalInterleave
open BoundInvocation (Input Reader distinct)
open PrototypeGuards (consume)
open JsProof.Test262.Runtime (Tokens)
open IteratorProposalConstruct (yieldLines)
open IteratorProposalValidation (lines)

abbrev lexAll := IteratorProposalGroups.lexAll

def generator : Reader Nat := fun ts => do
  let t ← consume [.lp,.word "function",.star,.lp,.rp,.lc,.word "for",.lp,.word "let"] ts
  let .word i :: t := t | none
  guard (BoundInvocation.identifier i)
  let .number n :: t ← consume [.eq,.number 0,.semi,.word i,.word "<"] t | none
  let t ← consume [.semi,.word "++",.word i,.rp,.lc,.word "yield",.word i,.semi,.rc,.rc] t
  return (n,← consume [.rp,.lp,.rp,.semi] t)

def decode (ts : Input) : Option Program := do
  let .word "let" :: .word source :: .eq :: ts := ts | none
  let (limit,.word "let" :: .word helper :: .eq :: .word lhs :: .dot :: .word m ::
    .lp :: .number width :: .rp :: .semi :: tail) ← generator ts | none
  guard (lhs == source && distinct [source,helper,"value","done"])
  let method ← IteratorProposal.ofName m
  guard (decide (method ≠ .includes))
  let c::cs ← commands 12 {source,helper} tail | none
  return ⟨limit,method,width,c::cs⟩

def parse (ts : Tokens) : Option Program := do
  guard (lines ts && yieldLines ts)
  decode (ts.map Runtime.Token.lexeme)

end JsProof.Test262.IteratorProposalInterleave

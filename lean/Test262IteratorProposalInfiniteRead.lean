import Test262IteratorProposalInfiniteRun

set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorProposalInfinite
open BoundInvocation (Input distinct)
open PrototypeGuards (consume bool)
open IteratorProposalValidation (lines)
open IteratorProposalConstruct (yieldLines)
open JsProof.Test262.Runtime (Tokens)

abbrev lexAll := IteratorProposalGroups.lexAll

def decode (ts : Input) : Option Program := do
  let .word "let" :: .word gen :: t := ts | none
  let .word i :: t ← consume [.eq,.word "function",.star,.lp,.rp,.lc,
    .word "for",.lp,.word "let"] t | none
  guard (distinct [gen,i])
  let t ← consume [.eq,.number 0,.semi,.semi,.word "++",.word i,.rp,.lc,
    .word "yield",.word i,.semi,.rc,.rc,.semi] t
  let .number n :: .rp :: .comma :: .word b :: .rp :: .semi :: [] ←
    consume [.word "assert",.dot,.word "sameValue",.lp,.word gen,.lp,.rp,.dot,
      .word "includes",.lp] t | none
  return ⟨n,← bool b⟩

def parse (ts : Tokens) : Option Program := do
  guard (lines ts && yieldLines ts)
  decode (ts.map Runtime.Token.lexeme)

end JsProof.Test262.IteratorProposalInfinite

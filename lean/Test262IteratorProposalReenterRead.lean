import Test262IteratorProposalReenterRun
import Test262IteratorProposalOrderTerms

/-! No automatic semicolon insertion between the counter and the
postfix increment, between return and the function, or between
return and the unreachable ordinary result literal. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorProposalReenter
open BoundInvocation (Input distinct)
open PrototypeGuards (consume)
open PrototypeGlobals (finish)
open IteratorProposalValidation (lines)
open IteratorProposalOrder (prepare assertion)
open JsProof.Test262.Runtime (Tokens)

abbrev lexAll := IteratorProposalGroups.lexAll

def tight : Tokens → Bool
  | ⟨.word "++",true⟩ :: _ => false
  | _::ts => tight ts
  | [] => true

def decode (ts : Input) : Option Program := do
  let .word "var" :: .word counter :: t := ts | none
  let .word it :: .semi :: .word "var" :: .word src :: t ←
    consume [.eq,.number 0,.semi,.word "var"] t | none
  guard (distinct [counter,it,src])
  let t ← consume [.eq,.lc,.word "get",.word "next",.lp,.rp,.lc,
    .word "return",.word "function",.lp,.rp,.lc,.word counter,.word "++",.semi] t
  let step : Input := [.word it,.dot,.word "next",.lp,.rp,.semi]
  let t ← consume [.word "return",.lc,.word "done",.colon,.word "false",.comma,
    .word "value",.colon,.number 0,.rc,.semi,.rc,.semi,.rc,.rc,.semi] (← consume step t)
  let (m,t) ← prepare (← consume [.word it,.eq] t)
  guard (decide (m ≠ .includes))
  let .number n :: .rp :: .semi :: t ← consume [.word src,.comma] t | none
  let (e,t) ← assertion t
  let t ← finish (← consume [.rc] (← consume step t))
  let .number count :: .rp :: .semi :: [] ←
    consume [.word "assert",.dot,.word "sameValue",.lp,.word counter,.comma] t | none
  return ⟨m,n,e,count⟩

def parse (ts : Tokens) : Option Program := do
  guard (lines ts && tight ts)
  decode (ts.map Runtime.Token.lexeme)

end JsProof.Test262.IteratorProposalReenter

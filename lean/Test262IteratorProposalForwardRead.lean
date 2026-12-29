import Test262IteratorProposalForwardTerms

set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorProposalForward
open BoundInvocation (Input distinct)
open PrototypeGuards (consume)
open IteratorProposalClosing (zero)
open IteratorProposalValidation (lines)
open IteratorProposalConstruct (yieldLines)
open JsProof.Test262.Runtime (Tokens)

abbrev lexAll := IteratorProposalGroups.lexAll

def counted (ts : Input) : Option Program := do
  let (gets,t) ← zero ts
  let (calls,t) ← zero t
  let (cls,t) ← classHead t
  let .word x :: .eq :: t ← consume [.word "++",.word gets,.semi,.word "let"] t | none
  let (src,t) ← loopBody [x,cls,gets,calls] t
  let t ← forward x (← consume [.word "++",.word calls,.semi] (← callback t))
  let .rc :: .word "let" :: .word it :: .eq :: t := t | none
  let (before,t) ← checks gets calls (← consume [.word "new",.word cls,.lp,.rp,.semi] t)
  let .word binding :: t ← consume [.word "for",.lp,.word "const"] t | none
  guard (distinct [binding,it,x,cls,gets,calls])
  let .word m :: .lp :: .number w :: .rp :: .rp :: .semi :: t ←
    consume [.word "of",.word it,.dot] t | none
  let method ← IteratorProposal.ofName m
  guard (decide (method ≠ .includes))
  let (after,[]) ← checks gets calls t | none
  return ⟨src,⟨method,w⟩,.emptyLoop before after⟩

def parse (ts : Tokens) : Option Program := do
  guard (lines ts && yieldLines ts)
  match ts.map Runtime.Token.lexeme with
  | .word "function" :: .star :: .word x :: t => direct x t
  | t => counted t

end JsProof.Test262.IteratorProposalForward

import Test262IteratorProposalSurfaceRun

set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorProposalSurface
open BoundInvocation (Input)
open PrototypeGuards (consume)
open PrototypeGlobals (finish)
open JsProof.Test262.Runtime (Tokens)

abbrev lexAll := BoundInvocation.lexAll

def decode : Input → Option Program
  | .word "typeof" :: .word "Iterator" :: .dot :: .word "prototype" :: .dot ::
    .word m :: .comma :: .str s :: tail => do
    let [] ← finish tail | none
    return ⟨← IteratorProposal.ofName m,.typeof s⟩
  | .word "Object" :: .dot :: .word "getPrototypeOf" :: .lp :: .word "Iterator" :: .dot ::
    .word "prototype" :: .dot :: .word m :: .rp :: .comma :: .word base :: .dot ::
    .word "prototype" :: tail => do
    guard (base == "Function" || base == "Object")
    let [] ← finish tail | none
    return ⟨← IteratorProposal.ofName m,.proto (base == "Function")⟩
  | _ => none

def parse (ts : Tokens) : Option Program := do
  let tail ← consume [.word "assert",.dot,.word "sameValue",.lp] (ts.map Runtime.Token.lexeme)
  decode tail

end JsProof.Test262.IteratorProposalSurface

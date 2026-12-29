import Test262IteratorProposalPlainTerms

set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.IteratorProposalPlain
open BoundInvocation (Input Reader distinct)
open PrototypeGuards (consume bool)
open PrototypeGlobals (finish)
open IteratorProposalValidation (lines)
open IteratorProposalOrder (prepare)
open IteratorProposalInterleave (commands)
open JsProof.Test262.Runtime (Tokens)

def same := consume [.word "assert",.dot,.word "sameValue",.lp]

def target : Reader ArrayScripts.Constant
  | .number n :: t => some (.whole false n,t)
  | .minus :: .number n :: t => some (.whole true n,t)
  | _ => none

def plain (it : String) (ts : Input) : Option Program := do
  let (n,.word "let" :: .word result :: .eq :: t) ← plainGetter it ts | none
  guard (distinct [it,result,"value","done"])
  let (m,t) ← prepare t
  let t ← consume [.word it,.comma] t
  if m = .includes then
    let (k,.rp :: .semi :: t) ← target t | none
    let .word hit :: .rp :: .semi :: [] ← consume [.word result,.comma] (← same t) | none
    return {source := ⟨n,false⟩,query := .search k (← bool hit)}
  let .number k :: .rp :: .semi :: t := t | none
  let c::cs ← commands 12 {source := it,helper := result} t | none
  return {source := ⟨n,false⟩,query := .grouped m k (c::cs)}

def count (gets : String) : Reader Nat := fun ts => do
  let .number n :: t ← consume [.word gets,.comma] (← same ts) | none
  return (n,← finish t)

def inherited (gets it : String) (ts : Input) : Option Program := do
  let (n,t) ← inheritedGetter it gets ts
  let (before,t) ← count gets t
  let (k,.rp :: .comma :: .word hit :: t) ←
    target (← consume [.word it,.dot,.word "includes",.lp] (← same t)) | none
  let (after,[]) ← count gets (← finish t) | none
  return ⟨⟨n,true⟩,.search k (← bool hit),before,after⟩

def decode : Input → Option Program
  | .word "let" :: .word x :: .eq :: .lc :: ts => plain x ts
  | .word "let" :: .word g :: .eq :: .number 0 :: .semi :: .word "let" ::
      .word it :: .eq :: .lc :: ts => inherited g it ts
  | _ => none

def parse (ts : Tokens) : Option Program := do
  guard (lines ts)
  decode (ts.map Runtime.Token.lexeme)

end JsProof.Test262.IteratorProposalPlain

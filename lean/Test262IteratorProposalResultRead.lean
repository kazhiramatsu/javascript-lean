import Test262IteratorProposalResultSteps

/-! Check both invocations and their receivers in order. A rebinding
of the generator, Iterator, assert, or the previous step is rejected. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.IteratorProposalResult
open BoundInvocation (Input Reader distinct)
open PrototypeGuards (consume bool)
open PrototypeGlobals (finish)
open IteratorProposal (Method ofName)
open IteratorProposalGroups (yields)
open IteratorProposalConstruct (yieldLines)
open IteratorProposalValidation (lines)
open JsProof.Test262.Runtime (Tokens)

abbrev lexAll := BoundInvocation.lexAll

def method : Reader (Method × Nat)
  | .dot :: .word s :: .lp :: .number size :: .rp :: t => do return ((← ofName s,size),t)
  | _ => none

def borrowed (f : String) (xs : List Nat) (ts : Input) : Option Program := do
  let .word s :: t ← consume [.word "Iterator",.dot,.word "prototype",.dot] ts | none
  let .number size :: .rp :: .semi :: t ← consume
    [.dot,.word "call",.lp,.word f,.lp,.rp,.comma] t | none
  let t ← match t with
    | .word "let" :: .word x :: t => do
      guard (distinct [f,x])
      consume [.eq,.word f,.lp,.rp,.semi,.word x] t
    | t => consume [.word f,.lp,.rp] t
  let ((m,n),[.semi]) ← method t | none
  return ⟨xs,[⟨← ofName s,size,true,none,.normal⟩,⟨m,n,false,none,.normal⟩]⟩

def named (ts : Input) : Option Program := do
  let .word f :: .lp :: .rp :: .lc :: t := ts | none
  guard (distinct [f])
  let (xs,t) ← yields 12 t
  if let .word "let" :: .word x :: t := t then
    guard (distinct [f,x])
    let ((m,n),.comma :: .str tag :: t) ← method (← consume
      [.eq,.word f,.lp,.rp,.semi,.word "assert",.dot,.word "sameValue",.lp,.word "typeof",.word x] t) | none
    let [] ← finish t | none
    return ⟨xs,[⟨m,n,false,none,.typeOf tag⟩]⟩
  borrowed f xs t

def immediate : Reader (List Nat) := fun ts => do
  let (xs,t) ← yields 12 (← consume [.lp,.word "function",.star,.lp,.rp,.lc] ts)
  return (xs,← consume [.rp,.lp,.rp] t)

def instanceTest (ts : Input) : Option Program := do
  let (xs,t) ← immediate ts
  let ((m,n),t) ← method t
  let [] ← finish (← consume [.word "instanceof",.word "Iterator"] t) | none
  return ⟨xs,[⟨m,n,false,none,.instanceOf⟩]⟩

def comparison (x : String) := consume [.word "assert",.dot,.word "sameValue",.lp,.word x]

def exhausted (x : String) (ts : Input) : Option Program := do
  let (xs,.semi :: .word "let" :: .word step :: t) ← immediate ts | none
  guard (distinct [x,step])
  let t ← consume [.eq,.word x,.dot,.word "next",.lp,.rp,.semi] t
  let t ← finish (← consume [.dot,.word "value",.comma,.word "undefined"] (← comparison step t))
  let .word done :: t ← consume [.dot,.word "done",.comma] (← comparison step t) | none
  let ((m,n),.comma :: .word b :: t) ← method (← comparison x (← finish t)) | none
  let [] ← finish t | none
  return ⟨xs,[⟨m,n,false,some (← bool done),.boolean (← bool b)⟩]⟩

def decode : Input → Option Program
  | .word "let" :: .word x :: .eq :: t => exhausted x t
  | .word "function" :: .star :: t => named t
  | .word "assert" :: .lp :: t => instanceTest t
  | _ => none

def parse (ts : Tokens) : Option Program := do
  guard (lines ts && yieldLines ts)
  decode (ts.map Runtime.Token.lexeme)

end JsProof.Test262.IteratorProposalResult

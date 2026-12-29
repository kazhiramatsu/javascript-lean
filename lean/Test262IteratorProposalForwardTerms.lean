import Test262IteratorProposalForwardProofs
import Test262IteratorProposalClosingTerms
import Test262IteratorProposalGroupsRead

/-! Direct exhaustion tests and empty-loop tests share only the
class header and forwarding callback. Resolve the distinct local
bindings before turning the getter into a projected instruction. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorProposalForward
open BoundInvocation (Input Reader distinct)
open PrototypeGuards (consume)
open PrototypeGlobals (finish)
open IteratorProposalClosing (Invocation construct)
open IteratorProposalGroups (yields)

def classHead : Reader String := fun ts => do
  let .word "class" :: .word cls :: t := ts | none
  let t ← consume [.word "extends",.word "Iterator",.lc,
    .word "get",.word "next",.lp,.rp,.lc] t
  return (cls,t)

def callback := consume [.word "return",.word "function",.lp,.rp,.lc]

def forward (x : String) := consume [.word "return",.word x,.dot,.word "next",.lp,.rp,.semi,
  .rc,.semi,.rc]

def rounds (it : String) : Nat → Input → Option Nat
  | _,[] => some 0
  | n+1,t => do
    let t ← consume [.word it,.dot,.word "next",.lp,.rp,.semi] t
    return (← rounds it n t)+1
  | _,_ => none

def direct (gen : String) (ts : Input) : Option Program := do
  let (ns,t) ← yields 16 (← consume [.lp,.rp,.lc] ts)
  let (cls,.word "let" :: .word x :: t) ← classHead t | none
  let t ← callback (← consume [.eq,.word gen,.lp,.rp,.semi] t)
  let t ← consume [.word "return",.lp,.rp,.lc,.word "throw",.word "new",
    .word "Test262Error",.lp,.rp,.semi,.rc,.rc] (← forward x t)
  let .word "let" :: .word it :: .eq :: t := t | none
  guard (distinct [gen,cls,x,it])
  let (act,t) ← construct cls t
  let n ← rounds it 16 t
  guard (n > 0)
  return ⟨.list ns,act,.direct n⟩

def loopBody (names : List String) : Reader Source := fun ts => do
  let .word i :: .eq :: .number a :: .semi :: t ←
    consume [.lp,.word "function",.star,.lp,.rp,.lc,.word "for",.lp,.word "let"] ts | none
  guard (distinct (i::names))
  let .number b :: t ← consume [.word i,.word "<"] t | none
  let t ← consume [.semi,.word "++",.word i,.rp,.lc,.word "yield",.word i,.semi,
    .rc,.rc,.rp,.lp,.rp,.semi] t
  return (.loop a b,t)

def asserted (x : String) : Reader Nat := fun ts => do
  let .number n :: t ← consume [.word "assert",.dot,.word "sameValue",.lp,.word x,.comma] ts | none
  return (n,← finish t)

def checks (gets calls : String) : Reader Counts := fun ts => do
  let (a,t) ← asserted gets ts
  let (b,t) ← asserted calls t
  return (⟨a,b⟩,t)

end JsProof.Test262.IteratorProposalForward

import Test262IteratorProposalOrderSteps

/-! Check every effect destination and every callback result. Only
the syntax of the literal controls which methods are installed.
Expected strings are read separately from compareArray. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.IteratorProposalOrder
open BoundInvocation (Input Reader)
open PrototypeGuards (consume)
open PrototypeGlobals (finish)
open IteratorProposalValidation (expression fault)
open IteratorProposalDirect (Arguments)
open IteratorProposal (Method)
open Objects.Iteration.Proposal (Fault)
open Values (Text)

def prepare : Reader Method := fun ts => do
  let .word m :: t ← consume [.word "Iterator",.dot,.word "prototype",.dot] ts | none
  return (← IteratorProposal.ofName m,← consume [.dot,.word "call",.lp] t)

def args (m : Method) : Reader Arguments := fun ts => do
  let (x,t) ← expression (← consume [.comma] ts)
  if let .rp :: .semi :: t := t then return (⟨m,x,none⟩,t)
  let (y,t) ← expression (← consume [.comma] t)
  return (⟨m,x,some y⟩,← consume [.rp,.semi] t)

def assertion : Reader Fault := fun ts => do
  let .word e :: t ← consume [.word "assert",.dot,.word "throws",.lp] ts | none
  return (← fault e,← consume [.comma,.word "function",.lp,.rp,.lc] t)

def push (log : String) : Reader Text := fun ts => do
  let .str text :: .rp :: .semi :: t ← consume [.word log,.dot,.word "push",.lp] ts | none
  return (text,t)

def receiverRead (log : String) : Reader Effects := fun ts => do
  let (a,t) ← push log (← consume [.lc,.word "get",.word "next",.lp,.rp,.lc] ts)
  let t ← consume [.word "return",.word "function",.lp,.rp,.lc,.word "return",.lc] t
  let t ← consume [.word "done",.colon,.word "true",.comma,.word "value",
    .colon,.word "undefined",.rc,.semi,.rc,.semi,.rc] t
  if let some rest := IteratorProposalSteps.brace t then return (⟨a,none⟩,rest)
  let (b,t) ← push log (← consume [.comma,.word "return",.lp,.rp,.lc] t)
  let t ← consume [.word "return",.lc,.rc,.semi,.rc] t
  return (⟨a,some b⟩,← IteratorProposalSteps.brace t)

def expected : Nat → Reader (List Text)
  | _,.rb :: ts => some ([],ts)
  | n+1,.str x :: ts => do
    if let .rb :: t := ts then return ([x],t)
    let (xs,t) ← expected n (← consume [.comma] ts)
    return (x::xs,t)
  | _,_ => none

def trial (log : String) : Reader Command := fun ts => do
  let (err,t) := match assertion ts with
    | none => (none,ts)
    | some (e,t) => (some e,t)
  let (m,t) ← prepare t
  let (events,t) ← receiverRead log t
  let (a,t) ← args m t
  let t ← if err.isSome then finish (← consume [.rc] t) else some t
  let (xs,t) ← expected 8 (← consume [.word "assert",.dot,.word "compareArray",
    .lp,.word log,.comma,.lb] t)
  return (.trial ⟨a,events,err,xs⟩,← finish t)

end JsProof.Test262.IteratorProposalOrder

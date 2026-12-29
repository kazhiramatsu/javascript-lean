import Test262IteratorProposalStepsProofs

/-! Parse ordinary method and accessor locations independently from
the assertion. A class method list has no object-literal commas. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.IteratorProposalSteps
open BoundInvocation (Input Reader distinct)
open PrototypeGuards (consume bool)
open IteratorProposalValidation (expression Argument)

def error : String → Option Error
  | "TypeError" => some .typeError
  | "Test262Error" => some .harness
  | _ => none

def throwing : Reader Error := fun ts => do
  let .word name :: t ← consume [.word "throw",.word "new"] ts | none
  let t := (consume [.lp,.rp] t).getD t
  return (← error name,← consume [.semi,.rc] t)

def brace : Input → Option Input
  | .comma :: .rc :: t | .rc :: t => some t
  | _ => none

def result : Reader Step := fun ts => do
  if let some t := consume [.word "get",.word "done",.lp,.rp,.lc] ts then
    let (err,t) ← throwing t
    let .number n :: t ← consume [.comma,.word "value",.colon] t | none
    return (.doneGetter err n,← brace t)
  let .word b :: t ← consume [.word "done",.colon] ts | none
  let (err,t) ← throwing (← consume [.comma,.word "get",.word "value",.lp,.rp,.lc] t)
  return (.valueGetter (← bool b) err,← brace t)

def nextMember : Reader Step := fun ts => do
  if let some t := consume [.word "get",.word "next",.lp,.rp,.lc] ts then
    let (e,t) ← throwing t
    return (.onRead e,t)
  let t ← consume [.word "next",.lp,.rp,.lc] ts
  if let some (e,t) := throwing t then return (.onCall e,t)
  let t ← consume [.word "return"] t
  if let some rest := consume [.word "null",.semi,.rc] t then return (.nullResult,rest)
  let (s,t) ← result (← consume [.lc] t)
  return (s,← consume [.semi,.rc] t)

def closing : Reader Error := fun ts => do
  throwing (← consume [.word "get",.word "return",.lp,.rp,.lc] ts)

def literal : Reader (String × Form) := fun ts => do
  let .word "let" :: .word it :: .eq :: .lc :: .word "__proto__" :: .colon :: ts := ts | none
  guard (BoundInvocation.identifier it)
  let (body,t) ← nextMember (← consume [.word "Iterator",.dot,.word "prototype",.comma] ts)
  if let some rest := brace t then
    return ((it,⟨false,body,none⟩),← consume [.semi] rest)
  let (err,t) ← closing (← consume [.comma] t)
  return ((it,⟨false,body,some err⟩),← consume [.semi] (← brace t))

def subclass : Reader (String × Form) := fun ts => do
  let .word "class" :: .word cls :: .word "extends" :: .word "Iterator" :: .lc :: ts := ts | none
  let (body,t) ← nextMember ts
  let (err,t) ← closing t
  let .rc :: .word "let" :: .word it :: .eq :: t := t | none
  guard (distinct [cls,it])
  return ((it,⟨true,body,some err⟩),← consume [.word "new",.word cls,.lp,.rp] t)

def arguments : Reader (IteratorProposal.Method × Argument) := fun ts => do
  let .dot :: .word method :: .lp :: ts := ts | none
  let (x,.rp :: tail) ← expression ts | none
  return ((← IteratorProposal.ofName method,x),tail)

def assertion (ts : Input) : Option (Error × Input) := do
  let .word e :: ts ← consume [.word "assert",.dot,.word "throws",.lp] ts | none
  return (← error e,← consume [.comma,.word "function",.lp,.rp,.lc] ts)

end JsProof.Test262.IteratorProposalSteps

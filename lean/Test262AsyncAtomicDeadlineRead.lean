import Test262AsyncAtomicDeadlineRun

/-!
A positive numeric timeout, one add and an explicit positive count on the same cell. The callback arrow has no line terminator before its token. The completion arrow calls the harness with zero arguments.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicDeadline
open Objects.DataViews (Format Span Bytes zeros residue)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open AtomicWaitGate (Layout)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (Query Response Probe Environment Responds respond respond_iff admitted
  gate area fmt inspected Good good_iff)

open AtomicNotify (Effect Waiter)
open AsyncAtomicImmediate (Work Ledger Job reserved arrayResult unitResult failedResult entry
  sequence Pending listen Ready During Collected collect shift Assertion Verified asserted
  asserted_iff ResultLog signal Delivered)

open AsyncAtomicNotify (WaitState Woken sleeper add signals notifiedText notifiedValue
  fulfilled deliver direct Single Prototypes Exposed Present allocate)

open AsyncFromSync (take tight textToken)

abbrev lex := AtomicAccess.lex

def readWait : Read Nat := fun t => do
  let (true,t) ← AtomicWaitGate.announce t | none
  let (⟨false,true,8⟩,t) ← AtomicWaitGate.readLayout t | none
  let t ← take [.word "let",.lc,.word "async",.comma,.word "value",.rc,.eq] t
  let t ← take [.word "Atomics",.dot,.word "waitAsync",.lp,.word "i32a"] t
  let ⟨.number n,_⟩::t ← take [.comma,.number 0,.comma,.number 0,.comma] t | none
  pure (n,← take [.rp,.semi] t)

def before (t : Tokens) : Option Tokens := do
  let t ← take [.word "async",.comma,.word "true",.comma] (← AtomicImmediate.same t)
  let t ← take [.str (ascii "The value of `async` is true"),.rp,.semi] t
  let t ← take [.word "assert",.lp,.word "value",.word "instanceof",.word "Promise",.comma] t
  let msg := "The result of evaluating `(value instanceof Promise)` is true"
  let t ← take [.str (ascii msg),.rp,.semi] t
  let t ← take [.word "Object",.dot,.word "getPrototypeOf",.lp,.word "value",.rp]
    (← AtomicImmediate.same t)
  let t ← take [.comma,.word "Promise",.dot,.word "prototype",.comma] t
  let msg := "Object.getPrototypeOf(value) must return the value of Promise.prototype"
  take [.str (ascii msg),.rp,.semi] t

def subscribe : Read Text := fun t => do
  let t ← take [.word "value",.dot,.word "then",.lp,.word "outcome"] t
  let t ← take [.arrow,.lc] (← tight t)
  let (expected,t) ← textToken (← take [.word "outcome",.comma] (← AtomicImmediate.same t))
  let t ← take [.comma,.str (ascii "The value of `outcome` is \"ok\""),.rp,.semi,.rc,.rp] t
  let t ← take [.dot,.word "then",.lp,.lp,.rp] t
  let t ← take [.arrow,.word "$DONE",.lp,.rp,.comma,.word "$DONE",.rp,.semi] (← tight t)
  pure (expected,t)

def readProgram : Read Program := fun t => do
  let (deadline,t) ← readWait t
  let (expected,t) ← subscribe (← before t)
  let t ← take [.word "Atomics",.dot,.word "add",.lp,.word "i32a"] t
  let t ← take [.comma,.number 0,.comma,.number 1,.rp,.semi] t
  let t ← take [.word "Atomics",.dot,.word "notify",.lp,.word "i32a"] t
  let ⟨.number count,_⟩::t ← take [.comma,.number 0,.comma] t | none
  pure (⟨deadline,count,expected⟩,← take [.rp,.semi] t)

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← readProgram ts | none
  pure p

theorem consumed (ok : parse ts = some p) : readProgram ts = some (p,[]) := by
  obtain ⟨⟨_,tail⟩,read,done⟩ := unpack ok
  cases tail <;> cases done
  exact read

end JsProof.Test262.AsyncAtomicDeadline

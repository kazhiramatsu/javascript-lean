import Test262AsyncIteratorClose

/-!
The async iterator captures the return promise's own resolver.
The public promise is observed before and after releasing it. The
two handlers set the same private flag. The counted loop has one
await of zero per iteration and no access to the other bindings.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorWait
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take text word datum Reader)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assign (lengthKey indexKey)
open IteratorObjects (iteratorKey)
open IteratorCells (State Memory)
open IteratorCells.Id (root source iterProto arrayProto stringProto arrayIter stringIter)
open IteratorCells (plain)
open Assignment.Closing (returnKey)
open AsyncIteratorReject (Parts)
open AsyncIteratorReject.Assertion (Constructor Placement Case allocate waitOn)
open AsyncIteratorCopy (Cell Item)

open AsyncIteratorClose (World Event Attempt Trace)
open AsyncIteratorReject.Assertion (establish attach transfer)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorStream.lexAll

structure Program where
  value : Nat
  count : Nat
  thrown : Constructor
  expected : Constructor
  deriving Repr, Lean.ToExpr

def Program.attempt (p : Program) : Attempt :=
  ⟨.custom ⟨true,p.value,.waiting⟩,.mapper false none p.thrown⟩

namespace Read
open AsyncIteratorClose.Read (first iterable mapper plainStmt number)
open AsyncIteratorReject.Read (head enter finish complete invoke)
open AsyncIteratorCopy.Read (rhs)

def producer : Reader Nat := fun t => do
  let ((true,n),t) ← first (← take [.word "let",.word "resolveReturn",.semi] t) | none
  let t ← take [.word "return",.lp,.rp,.lc,.word "return",.word "new",.word "Promise",.lp,
    .lp,.word "resolve",.rp,.arrow,.lc,.word "resolveReturn",.eq,.word "resolve",.semi,
    .rc,.rp,.semi,.rc,.comma] t
  let (true,t) ← iterable t | none
  return (n,t)

def flagger : Parts :=
  [.lp,.rp,.arrow,.lc,.word "settled",.eq,.word "true",.semi,.rc]

def subject : Reader Constructor := fun t => do
  let t ← take ([.word "let",.word "settled",.eq,.word "false",.semi] ++ rhs "resultPromise") t
  let (.mapper false none why,t) ← mapper none (← take [.word "iterator",.comma] (← invoke t)) | none
  let t ← take ([.rp,.semi,.word "resultPromise",.dot,.word "then",.lp] ++ flagger ++
    [.comma] ++ flagger ++ [.rp,.semi]) t
  return (why,t)

def loop : Reader Nat := fun t => do
  let (n,t) ← number (← take [.word "for",.lp,.word "let",.word "i",.eq,.decimal 0,
    .semi,.word "i",.word "<"] t)
  guard (0 < n ∧ n ≤ 32)
  return (n,← take [.semi,.word "i",.word "++",.rp,.lc,
    .word "await",.decimal 0,.semi,.rc] t)

def same : Parts := [.word "assert",.dot,.word "sameValue",.lp]

def release (t : Tokens) : Option Tokens := do
  let t ← plainStmt (← take (same ++ [.word "typeof",.word "resolveReturn",.comma,
    .str (Assignments.ascii "function")]) t)
  let t ← plainStmt (← take (same ++ [.word "settled",.comma,.word "false"]) t)
  take [.word "resolveReturn",.lp,.lc,.rc,.rp,.semi] t

def observe (t : Tokens) : Option Constructor := do
  let (expected,t) ← head true t
  let t ← finish (← take [.word "resultPromise"] t)
  complete (← plainStmt (← take [.word "assert",.lp,.word "settled"] t))
  return expected

end Read

def parse (ts : Tokens) : Option Program := do
  let (n,t) ← Read.producer ts
  let (reason,t) ← Read.subject (← AsyncIteratorReject.Read.enter t)
  let (ticks,t) ← Read.loop t
  let expected ← Read.observe (← Read.release t)
  return ⟨n,ticks,reason,expected⟩
end JsProof.Test262.AsyncIteratorWait

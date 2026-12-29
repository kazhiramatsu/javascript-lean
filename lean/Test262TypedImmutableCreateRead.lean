import Test262TypedImmutableCreateSyntax

/-!
Preserve all three literal results in the iterator's private queue.
The observer has a separate done and value getter. A nonempty list
of parsed fragments must follow the same ordering as the full reader.
Fragment boundaries follow semicolons and contain a line break.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedImmutableCreate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Immutable (Access)
open TypedArrayFamily (Family Features Factory Visits)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take datum text word Reader)
open TypedCallback.Read (binding raises finish)
open Assignments (ascii)

open TypedImmutableGate.Read (head callback coercion dense compare onlyImmutable)
open TypedImmutableSpecies.Read (getter push release)

namespace Read

def result (done : Bool) : Reader ResultData := fun t => do
  let t ← take [.lc,.word "done",.colon,.word (if done then "true" else "false"),
    .comma,.word "value",.colon] t
  let (x,t) ← text t
  let (msg,t) ← text (← take [.comma,.word "msg",.colon] t)
  return (⟨x,msg⟩,← take [.rc] t)

def iterable : Reader Piece := fun t => do
  let t ← define (← take (binding "srcIterable") (← reset t))
  let t ← iteratorGetter (← take [.lc,.rc] t)
  let t ← take [.word "function",.word "getIterator",.lp,.rp,.lc] t
  let t ← take (binding "itor") (← push "call source[Symbol.iterator]" t)
  let t ← take [.lc,.word "get",.word "next",.lp,.rp,.lc] t
  let t ← take (binding "iterationResults") (← push "get source iterator.next" t)
  let (x,t) ← result false (← take [.lb] t)
  let (y,t) ← result true (← take [.comma] t)
  let (z,t) ← result true (← take [.comma] t)
  return (.iterable ⟨x,y,z⟩,← take [.rb,.semi] t)

def fieldLog (field label : String) (t : Tokens) : Option Tokens := do
  let t ← take [.word "calls",.dot,.word "push",.lp,.str (ascii label),.plus] t
  take [.word "result",.dot,.word field,.rp,.semi] t

def spy (field : String) (t : Tokens) : Option Tokens := do
  let t ← take [.word "get",.word field,.lp,.rp,.lc] t
  let t ← fieldLog field ("get iterationResult." ++ field ++ " ") t
  take [.word "return",.word "result",.dot,.word field,.semi,.rc] t

def restore (t : Tokens) : Option Tokens := do
  let t ← take [.rc,.semi,.word "return",.word "resultSpy",.semi,.rc,.semi] t
  let t ← take [.word "return",.word "next",.semi,.rc,.rc,.semi] t
  let t ← take [.word "return",.word "itor",.semi,.rc,.word "return",.word "getIterator",.semi] t
  release t

def next : Reader Piece := fun t => do
  let t ← take [.word "function",.word "next",.lp,.rp,.lc] t
  let t ← take [.word "iterationResults",.dot,.word "shift",.lp,.rp,.semi] (← take (binding "result") t)
  let t ← take (binding "resultSpy") (← fieldLog "msg" "source iterator " t)
  let t ← spy "done" (← take [.lc] t)
  let t ← spy "value" (← take [.comma] t)
  return (.next,← restore t)

def step : Reader Piece := fun t => do
  if let some hit := start t then return hit
  if let some hit := ofItems t then return hit
  if let some hit := arrayLike t then return hit
  if let some hit := iterable t then return hit
  if let some hit := next t then return hit
  if let some (log,t) := observe "srcIterable" t then return (.observe log,t)
  return (.done,← onlyImmutable t)

end Read

def read (s : String) : Option Piece := do
  let .ok t := lexAll s | none
  let (piece,[]) ← Read.step t | none
  return piece

def grouped : List Piece → Option Program
  | [.start false,.ofItems log,.done] => some (.ofItems log)
  | [.start true,.arrayLike a,.iterable data,.next,.observe b,.done] => some (.from data a b)
  | _ => none

def parse (t : Tokens) : Option Program := do
  let (.start fromSource,t) ← Read.start t | none
  if fromSource then
    let (.arrayLike a,t) ← Read.arrayLike t | none
    let (.iterable data,t) ← Read.iterable t | none
    let (.next,t) ← Read.next t | none
    let (b,t) ← Read.observe "srcIterable" t
    let [] ← onlyImmutable t | none
    return (.from data a b)
  let (.ofItems log,t) ← Read.ofItems t | none
  let [] ← onlyImmutable t | none
  return (.ofItems log)
end JsProof.Test262.TypedImmutableCreate

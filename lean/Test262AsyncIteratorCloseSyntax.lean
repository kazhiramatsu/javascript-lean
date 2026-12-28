import Test262AsyncIteratorRejectRead
import Test262AsyncIteratorCopyAdapter
import Test262AsyncIteratorRejectProbe

/-!
ECMA-262 2026 §§7.4.14–15 and 23.1.2.2. Source-directed parsing of
the next and return methods, the mapper body and the left-hand-side
descriptor. A returned promise, an immediate iterator result, and a
rejected promise are different input shapes. ASI is admitted only at
a closing brace or a checked line break before a new statement.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorClose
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
open AsyncIteratorReject (Tokens Parts)
open AsyncIteratorReject.Assertion (Constructor Placement Case allocate waitOn)
open AsyncIteratorCopy (Cell Item)

def lexAll := IteratorStream.lexAll

inductive Exit where
  | ordinary
  | resolved
  | rejected (ctor : Constructor)
  | waiting
  deriving Repr, Lean.ToExpr

structure Channel where
  asyncSource : Bool
  value : Nat
  exit : Exit
  deriving Repr, Lean.ToExpr

inductive Source where
  | literal (xs : List Cell) (values : Bool)
  | custom (ch : Channel)
  deriving Repr, Lean.ToExpr

inductive Cause where
  | mapper (isAsync : Bool) (checked : Option Nat) (ctor : Constructor)
  | locked
  deriving Repr, Lean.ToExpr

structure Attempt where
  source : Source
  cause : Cause
  deriving Repr, Lean.ToExpr

structure Program where
  assertion : Case Attempt
  deriving Repr, Lean.ToExpr

namespace Read

open AsyncIteratorReject.Read (ctor head enter call invoke finish complete)
open AsyncIteratorCopy.Read (list cell message rhs)

def number := AsyncIteratorCopy.Read.number

def endStmt (t : Tokens) : Option Tokens :=
  match t with
  | ⟨.semi,_,_⟩::rest => some rest
  | ⟨.rc,_,_⟩::_ => some t
  | ⟨_,_,true⟩::_ => some t
  | _ => none

theorem joined (pos : Nat) (t : Tokens) :
    endStmt (⟨.word "asyncTest",pos,false⟩::t) = none := rfl

def plainStmt (t : Tokens) : Option Tokens := do endStmt (← take [.rp] (← message t))

def throwExpr : Reader Constructor := fun t => do
  let (ctor,t) ← ctor (← take [.word "new"] t)
  let t ← match take [.lp] t with
    | some t => take [.rp] ((text t).map Prod.snd |>.getD t)
    | none => some t
  return (ctor,t)

def arrow (param : Option String) (t : Tokens) : Option Tokens :=
  match param with
  | some "v" => take [.word "v",.arrow] t
  | some x => take [.lp,.word x,.rp,.arrow] t
  | none => take [.lp,.rp,.arrow] t

def mapper (param : Option String) : Reader Cause := fun t => do
  let (asyncBody,t) ← match take [.word "async"] t with
    | some (tok::rest) => do
      guard (!tok.line)
      pure (true,tok::rest)
    | some [] => none
    | none => some (false,t)
  let t ← take [.lc] (← arrow param t)
  let (check,t) ← if param = some "val" then do
    let (n,t) ← number (← take [.word "assert",.dot,.word "sameValue",.lp,.word "val",.comma] t)
    pure (some n,← plainStmt t)
  else pure (none,t)
  let (why,t) ← throwExpr (← take [.word "throw"] t)
  return (.mapper asyncBody check why,← take [.rc] (← endStmt t))

def resolved : Parts := [.word "Promise",.dot,.word "resolve",.lp]
def rejected : Parts := [.word "Promise",.dot,.word "reject",.lp]

def returned : Reader Exit := fun t => do
  if let some t := take rejected t then
    let (why,t) ← throwExpr t
    return (.rejected why,← take [.rp] t)
  let start := take resolved t
  let t ← take [.lc,.word "done",.colon,.word "true",.rc] (start.getD t)
  if start.isSome then return (.resolved,← take [.rp] t)
  return (.ordinary,t)

def leave (name : String) : Reader Exit := fun t => do
  let t ← take [.word "return",.lp,.rp,.lc,.word name,.eq,.word "true",.semi,.word "return"] t
  let (exit,t) ← returned t
  return (exit,← take [.rc,.comma] (← endStmt t))

def iterable : Reader Bool := fun t => do
  let (site,t) ← AsyncIteratorReject.Read.property t
  let b ← match site with
    | .asyncIterator => some true
    | .iterator => some false
    | .length => none
  let t ← take [.lp,.rp,.lc,.word "return",.word "this",.semi,.rc,.rc] t
  return (b,← endStmt t)

def first : Reader (Bool × Nat) := fun t => do
  let t ← take (rhs "iterator" ++ [.lc,.word "next",.lp,.rp,.lc,.word "return"]) t
  let start := take resolved t
  let (n,t) ← number (← take [.lc,.word "value",.colon] (start.getD t))
  let t ← take [.comma,.word "done",.colon,.word "false",.rc] t
  let t ← if start.isSome then take [.rp] t else some t
  return ((start.isSome,n),← take [.rc,.comma] (← endStmt t))

def custom : Reader (String × Channel) := fun t => do
  let (flag,t) ← word (← take [.word "let"] t)
  guard (flag = "closed" ∨ flag = "returnCalled")
  let ((promised,n),t) ← first (← take [.eq,.word "false",.semi] t)
  let (exit,t) ← leave flag t
  let (isAsync,t) ← iterable t
  guard (isAsync = promised)
  match exit with
  | .ordinary => guard (!isAsync)
  | .resolved | .rejected _ => guard isAsync
  | .waiting => none
  return ((flag,⟨isAsync,n,exit⟩),t)

end Read
end JsProof.Test262.AsyncIteratorClose

import Test262AsyncIteratorRejectHarnessLaws
import Test262AsyncIteratorCopySetup

/-!
The only template expression in this fragment is typeof v with v
bound by a loop over freshly constructed non-callables. The diagnostic
is never evaluated on an unknown lexical environment. A method marker
starts with a backtick that no accepted identifier can contain.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorReject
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
open IteratorCells.Id (root source iterProto arrayProto stringProto arrayIter stringIter)
open IteratorCells (plain)
open Assertion (Constructor Placement Case)
open KeyedTable.Read (Atom)

abbrev Tokens := Lex.Tokens
abbrev Parts := List KeyedTable.Read.Atom

inductive Site where
  | asyncIterator | iterator | length
  deriving Repr, Lean.ToExpr

def Site.property : Site → Key
  | .asyncIterator => AsyncIteratorCopy.asyncKey
  | .iterator => iteratorKey
  | .length => lengthKey

inductive Leaf where
  | scalar (d : Datum)
  | symbol
  | ordinary
  deriving Repr, Lean.ToExpr

inductive Subject where
  | nullish (missing : Bool)
  | invalidMapper (v : Leaf)
  | badMethod (site : Site) (v : Leaf)
  | getter (site : Site)
  | bigint (n : Int)
  | large (n : Nat)
  | element
  | generator (isAsync : Bool)
  deriving Repr, Lean.ToExpr

structure Program where
  assertions : List (Case Subject)
  deriving Repr, Lean.ToExpr

def marker (isAsync : Bool) : String :=
  if isAsync then "@@asyncIterator" else "@@iterator"

def template (isAsync : Bool) := "\u0060" ++ marker isAsync ++ " = \u0024{typeof v}\u0060"

def diagnostic (cs : List Char) (a : Bool) : Option (Lex.Kind × Nat × List Char) := do
  let tag := template a
  let chars := bytes tag
  guard (chars.isPrefixOf cs)
  return (.word tag,chars.length,cs.drop chars.length)

def atom (line : Bool) (c : Char) (cs : List Char) : Option (Lex.Kind × Nat × List Char) :=
  if c.toNat = 96 then diagnostic (c::cs) false <|> diagnostic (c::cs) true
  else IteratorStream.punctuation line c cs

def scan (pos : Nat) (line : Bool) (rev : Tokens) : Nat → List Char → Option Tokens
  | _, [] => some rev.reverse
  | 0, _ => none
  | n+1, '/' :: '/' :: cs =>
    let (next,rest) := ArrayLines.comment (pos+2) cs
    scan next line rev n rest
  | n+1, '/' :: '*' :: cs => do
    let (width,inside,tail) ← ArrayBlocks.block cs
    scan (pos+2+width) (line || inside) rev n tail
  | n+1, c :: cs => do
    guard (decide (c.toNat < 128))
    if whitespace c then
      return ← scan (pos+1) (line || c == '\n' || c == '\r') rev n cs
    guard (!(line && ArrayScan.restricted rev))
    let (kind,width,tail) ← atom line c cs
    scan (pos+width) false (⟨kind,pos,line⟩::rev) n tail

def lexAll (s : String) : Result Tokens :=
  let cs := bytes s
  if KeyedScan.safeLines cs then
    match scan 0 false [] s.utf8ByteSize cs with
    | some ts => .ok ts
    | none => reject "syntax" "unsupported async factory token"
  else reject "syntax" "unsupported Unicode line separator"

theorem reserved (a : Bool) : identifier (template a) = false := by cases a <;> rfl

namespace Read

def ctor : Reader Constructor
  | ⟨.word "Error",_,_⟩::t => some (.error,t)
  | ⟨.word "TypeError",_,_⟩::t => some (.typeError,t)
  | ⟨.word "RangeError",_,_⟩::t => some (.rangeError,t)
  | ⟨.word "Test262Error",_,_⟩::t => some (.testError,t)
  | _ => none

def asyncArrow (t : Tokens) : Option Tokens := do
  let ⟨.lp,_,false⟩::r ← take [.word "async"] t | none
  take [.rp,.arrow] r

def enter (t : Tokens) : Option Tokens :=
  AsyncIteratorCopy.Read.enter t <|> do
    let t ← asyncArrow (← take [.word "asyncTest",.lp] t)
    take [.lc] t

def head (awaited : Bool) : Reader Constructor := fun t => do
  let t ← if awaited then take [.word "await"] t else some t
  let (ctor,t) ← ctor (← take [.word "assert",.dot,.word "throwsAsync",.lp] t)
  return (ctor,← take [.comma,.lp,.rp,.arrow] t)

def finish (t : Tokens) : Option Tokens := do
  take [.rp,.semi] (← AsyncIteratorCopy.Read.message t)

def complete (t : Tokens) : Option Unit := do
  let [] ← take [.rc,.rp,.semi] t | none
  return ()

def thrown (t : Tokens) : Option Tokens := do
  let t ← take [.lc,.word "throw",.word "new",.word "Test262Error"] t
  let t ← match take [.lp] t with
    | some t => take [.rp] ((text t).map Prod.snd |>.getD t)
    | none => some t
  take [.rc] ((take [.semi] t).getD t)

def leaf : Reader Leaf := fun t => do
  if let some t := take [.word "Symbol",.lp,.rp] t then return (.symbol,t)
  if let some t := take [.lc,.rc] t then return (.ordinary,t)
  let (d,t) ← datum t
  return (.scalar d,t)

def property : Reader Site := fun t => do
  if let some t := take [.word "length"] t then return (.length,t)
  let (k,t) ← word (← take [.lb,.word "Symbol",.dot] t)
  let site ← match k with
    | "asyncIterator" => some Site.asyncIterator
    | "iterator" => some Site.iterator
    | _ => none
  return (site,← take [.rb] t)

end Read
end JsProof.Test262.AsyncIteratorReject

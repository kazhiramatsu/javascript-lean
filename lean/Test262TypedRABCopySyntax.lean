import Test262IteratorSearchConversion

/-!
Represent a coercion site separately from each literal index.
The same hook can run more than once, in distinct argument slots,
and mutate cells before yielding the primitive index.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABCopy
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open DataViews (Bytes zeros)
open Resizable (Block Resize)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Image extent)
open IteratorStable (Rule Writes empty)
open IteratorSearch (Edit argument start update)
open ArrayRange (Copy)
open KeyedTable.Read (Reader take text)
open IteratorResize.Read (width nat)
open Assignments (ascii)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorSearch.lexAll

inductive Where where
  | target | first | last
  deriving Repr, Lean.ToExpr, DecidableEq

structure Call where
  slot : Where
  other : Nat
  finish : Option Nat := none
  deriving Repr, Lean.ToExpr

inductive Action where
  | assign
  | reset
  | throws (q : Call)
  | returned (q : Call) (expected : List Datum)
  deriving Repr, Lean.ToExpr

structure Scenario where
  fixed : Bool
  growth : Bool
  resize : Nat
  returns : Nat
  actions : List Action
  deriving Repr, Lean.ToExpr

inductive Piece where
  | helper
  | scenario (r : Scenario)
  deriving Repr, Lean.ToExpr

structure Program where
  cases : List Scenario
  deriving Repr, Lean.ToExpr

namespace Read

def arrow : Tokens → Option Tokens
  | ⟨.word "=>",_,false⟩::ts => some ts
  | _ => none

def linear (name : String) (limit : KeyedTable.Read.Atom) (t : Tokens) : Option Tokens := do
  let t ← take [.word "for",.lp,.word "let",.word "i",.eq,.decimal 0,.semi,
    .word "i",.word "<",limit,.semi,.word "++",.word "i",.rp,.lc] t
  let t ← take [.word name,.lb,.word "i",.rb,.eq,.word "MayNeedBigInt",.lp] t
  take [.word name,.comma,.word "i",.rp,.semi,.rc] t

def helper (t : Tokens) : Option Tokens := do
  let t ← take [.word "const",.word "fillWithIndexes",.eq,.lp,.word "ta",
    .comma,.word "length",.rp] t
  let t ← linear "ta" (.word "length") (← take [.lc] (← arrow t))
  let ⟨.word "ta",_,false⟩::t ← take [.word "return"] t | none
  take [.semi,.rc,.semi] t

def resize : Reader Nat := fun t => do
  let (n,t) ← width (← take [.word "rab",.dot,.word "resize",.lp] t)
  return (n,← take [.rp,.semi] t)

def cell (n : Nat) (t : Tokens) : Option Tokens := do
  let t ← take [.word "lengthTracking",.lb,.decimal n,.rb,.eq,.word "MayNeedBigInt",.lp] t
  take [.word "lengthTracking",.comma,.decimal n,.rp,.semi] t

def hook (grow : Bool) : Reader (Nat × Nat) := fun t => do
  let t ← take [.word "const",.word "evil",.eq] t
  let t ← if grow then take [.lc,.word "valueOf",.colon] t else some t
  let t ← arrow (← take [.lp,.rp] t)
  let (bytes,t) ← resize (← take [.lc] t)
  let t ← if grow then do cell 5 (← cell 4 t) else some t
  let ⟨.decimal n,_,false⟩::t ← take [.word "return"] t | none
  guard (n ≤ 8)
  let t ← take [.semi,.rc] t
  return ((bytes,n),← take [.semi] (← if grow then take [.rc] t else some t))

def site (grow : Bool) :=
  if grow then take [.word "evil"] else take [.lc,.word "valueOf",.colon,.word "evil",.rc]

def stop : Reader (Option Nat) := fun t => do
  if let some t := take [.rp,.semi] t then return (none,t)
  let (n,t) ← nat (← take [.comma] t)
  return (some n,← take [.rp,.semi] t)

def invoke (fixed grow : Bool) : Reader Call := fun t => do
  let name := if fixed then "fixedLength" else "lengthTracking"
  let t ← take [.word name,.dot,.word "copyWithin",.lp] t
  if let some t := site grow t then
    let (a,t) ← nat (← take [.comma] t)
    let (b,t) ← stop t
    return (⟨.target,a,b⟩,t)
  let (a,t) ← nat t
  let t ← take [.comma] t
  if let some t := site grow t then
    let (b,t) ← stop t
    return (⟨.first,a,b⟩,t)
  let (b,t) ← nat t
  let t ← site grow (← take [.comma] t)
  return (⟨.last,a,some b⟩,← take [.rp,.semi] t)

end Read
end JsProof.Test262.TypedRABCopy

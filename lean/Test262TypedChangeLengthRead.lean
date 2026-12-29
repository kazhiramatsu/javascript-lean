import Test262TypedChangeLengthShadow

/-!
The grammar fixes four shadowing intervals, rechecks every assertion,
and permits ASI only at a line break before a new word statement.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedChangeLength
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open DataViews (Bytes History Encoding Update Admits replay)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding same raises finish)
open TypedArrays.Replacement (Plan Checked plan)
open TypedColumn (normalize Writes Normalized)
open TypedArrayStates (Layout target targetId bufferId callbackId)
open TypedWith (Image fetches Copied)
open TypedSameType (Independent Stored)
open TypedSpeciesDefault (fresh)
open TypedArrayBrands (Entry resolve enter)
open TypedSpan (Every every)
open TypedCtorNew (Source Made)
open TypedArrays.Order (InOrder)

open TypedChange (Row Action Origin Invoked)
open TypedCallbackLength (Installation ownBase installed parent)
open TypedArrayFamily (address)
open Assign (lengthKey)
open Properties (Fields Applied)
abbrev Tokens := TypedChange.Tokens
def lexAll := TypedChange.lexAll

structure Program where
  row : Row
  deriving Repr, Lean.ToExpr

namespace Read

def endCall : Tokens → Option Tokens
  | ⟨.semi,_,_⟩::t => some t
  | t@(⟨.word _,_,true⟩::_) => some t
  | _ => none

def bindingAt (x : String) (first : Bool) : Parts :=
  if first then binding x else [.word x,.eq]

def newView (first : Bool) : Reader Column := fun ts => do
  let (xs,t) ← TypedChange.Read.array (← take (bindingAt "ta" first ++
    [.word "new",.word "TA",.lp,.word "makeCtorArg",.lp]) ts)
  return (xs,← take [.rp,.rp,.semi] t)

def patch (n : Nat) (t : Tokens) : Option Tokens :=
  take [.word "setLengthOnPrototype",.lp,.decimal n,.rp,.semi] t

def define (n : Nat) (t : Tokens) : Option Tokens := do
  endCall (← take [.word "Object",.dot,.word "defineProperty",.lp,.word "ta",.comma,
    .str (ascii "length"),.comma,.lc,.word "value",.colon,.decimal n,.rc,.rp] t)

def run (first proto : Bool) (n : Nat) (xs : Column) : Reader Row := fun t => do
  let t ← (if proto then patch n t else define n t)
  let (a,t) ← TypedChange.Read.op false (← take (bindingAt "res" first ++ [.word "ta"]) t)
  let t ← endCall t
  let t ← (if proto then patch 3 t else some t)
  let (expected,t) ← TypedChange.Read.array (← take
    (TypedChange.Read.compare ++ [.word "res",.comma]) t)
  let t ← take [.rp,.semi] t
  let t ← (if proto then some t else take (same ++
    [.word "res",.dot,.word "length",.comma,.decimal 3,.rp,.semi]) t)
  return (⟨.literal true xs,a,expected⟩,t)

def setter (t : Tokens) : Option Tokens := do
  let ⟨.word "=>",_,false⟩::t ← take [.word "function",.word "setLengthOnPrototype",
    .lp,.word "length",.rp,.lc,.word "Object",.dot,.word "defineProperty",.lp,
    .word "TypedArray",.dot,.word "prototype",.comma,.str (ascii "length"),.comma,
    .lc,.word "get",.colon,.lp,.rp] t | none
  take [.word "length",.comma,.rc,.rp,.semi,.rc] t

def agrees (a b : Row) : Bool := decide (a.origin = b.origin ∧ a.op = b.op ∧ a.expected = b.expected)

end Read

def parse (ts : Tokens) : Option Program := do
  let (xs,t) ← Read.newView true (← TypedWith.Read.arrow ts)
  let (a,t) ← Read.run true false 2 xs t
  let (ys,t) ← Read.newView false t
  let (b,t) ← Read.run false false 5 ys t
  let t ← Read.setter (← take TypedWith.Read.close t)
  let (zs,t) ← Read.newView true (← TypedWith.Read.arrow t)
  let (c,t) ← Read.run true true 2 zs t
  let (d,t) ← Read.run false true 5 zs t
  let [] ← take [.rc,.comma,.word "null",.comma,.lb,.str (ascii "passthrough"),.rb,.rp,.semi] t | none
  guard (Read.agrees a b && Read.agrees a c && Read.agrees a d)
  return ⟨a⟩
end JsProof.Test262.TypedChangeLength

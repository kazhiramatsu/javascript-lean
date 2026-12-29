import Test262TypedChangeRun

/-!
One fixed local subtraction comparator, or built-in ordering.
Direct constructor calls ignore the auxiliary factory supplied by the helper.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedChange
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

structure Program where
  rows : List Row
  deriving Repr, Lean.ToExpr

namespace Read

def comparator (ts : Tokens) : Option Tokens := do
  let (⟨.word "b",_,false⟩ :: t) ← take [.word "function",.word "reverseNumericCompare",
    .lp,.word "a",.comma,.word "b",.rp,.lc,.word "return"] ts | none
  take [.minus,.word "a",.semi,.rc] t

def row (desc : Bool) : Reader Row := fun ts => do
  let (xs,t) ← array (← take (compare ++ [.word "new",.word "TA",.lp]) ts)
  let (method,t) ← op desc (← take [.rp] t)
  if let .replace .. := method then none
  let (expected,t) ← array (← take [.comma] t)
  return (⟨.literal false xs,method,expected⟩,← finish t)

def many (desc : Bool) : Nat → Tokens → Option (List Row)
  | 0,_ => none
  | n+1,t => do
    if let some [] := take [.rc,.rp,.semi] t then return []
    let (r,t) ← row desc t
    return r :: (← many desc n t)

def body (desc : Bool) (ts : Tokens) : Option Program := do
  let (⟨.word "=>",_,false⟩ :: t) ← take
    [.word "testWithTypedArrayConstructors",.lp,.word "TA"] ts | none
  return ⟨← many desc 9 (← take [.lc] t)⟩

end Read

def parse (ts : Tokens) : Option Program := do
  if let some t := Read.comparator ts then Read.body true t
  else Read.body false ts

def verify (p : Program) :=
  !p.rows.isEmpty && p.rows.all fun r => !r.origin.source.via && r.valid

structure Passed (p : Program) : Prop where
  nonempty : p.rows.isEmpty = false
  all : ∀ (flags : Features) half le, Every (fun _ =>
    Visits (fun e => Every (fun r => Invoked r e .passthrough le) p.rows)
      (Family.numeric.elements half)) flags.factories

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,Bool.not_eq_true'] at ok
  refine ⟨ok.1,fun flags half le => every fun _ _ =>
    TypedArrayFamily.visits_iff.mpr fun e mem => every fun r member => ?_⟩
  have pair := (checked_all _ _).mp ok.2 r member
  rw [Bool.and_eq_true,Bool.not_eq_true'] at pair
  have selected : Factory.passthrough ∈ TypedCtorNew.options r.origin.source.via flags := by
    rw [pair.1,TypedCtorNew.options]
    change Factory.passthrough ∈ flags.direct
    rw [Features.only_passthrough];exact .head _
  exact invoke (flags:=flags) pair.2 mem (fun bad => by rw [pair.1] at bad;cases bad) selected le

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedChange

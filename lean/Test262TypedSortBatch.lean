import Test262TypedSortPlan

/-!
Preserve constructor order, the optional Float16 case, and direct
BigInt64 construction. The mutable helper argument excludes immutable
inputs before each supplied constructor is called.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSort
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

open TypedColumn (Built witness ready)
open TypedChange (Gathered)
open TypedArrayIndex (Sample)
open ArraySort (Keyer SortKey)
open TypedArrays.Order (order)
open TypedArrays.Species (big)
inductive Group where
  | numeric | ints | floats | signed | bigints | direct
  deriving Repr, Lean.ToExpr, DecidableEq

def Group.elements (half : Bool) : Group → List Element
  | .numeric => Family.numeric.elements half
  | .ints => TypedArrayFamily.integers
  | .floats => TypedArrayFamily.floats half
  | .signed => TypedArrayFamily.floats half ++ [.int8,.int16,.int32]
  | .bigints => Family.big.elements half
  | .direct => [.bigInt64]

def Group.via : Group → Bool
  | .direct => false
  | _ => true

def Group.family : Group → Family
  | .bigints | .direct => .big
  | _ => .numeric

theorem Group.contains {half : Bool} {g : Group} {e : Element}
    (mem : e ∈ g.elements half) : e ∈ g.elements true := by
  cases half with
  | true => exact mem
  | false =>
    cases g with
    | ints | bigints | direct => exact mem
    | numeric =>
      exact (Family.numeric.admitted e true).mpr
        ⟨((Family.numeric.admitted e false).mp mem).1,.inl rfl⟩
    | floats | signed =>
      cases mem with
      | head => exact .head _
      | tail _ t => cases t with
        | head => exact .tail _ (.head _)
        | tail _ u => exact .tail _ (.tail _ (.tail _ u))

structure Batch where
  group : Group
  rows : List Row
  deriving Repr, Lean.ToExpr

def Batch.valid (b : Batch) :=
  !b.rows.isEmpty && (b.group.elements true).all
    fun e => b.rows.all (TypedSort.valid b.group.via e)

structure Checked (b : Batch) (flags : Features) (half le : Bool) : Prop where
  nonempty : b.rows.isEmpty = false
  all : Every (fun f => Visits (fun e => Every (fun r => Invoke b.group.via r e f le) b.rows)
    (b.group.elements half)) (TypedCtorNew.options b.group.via flags)

theorem checked {b : Batch} {flags : Features}
    (ok : b.valid = true) (off : flags.immutable = false) (half le : Bool) :
    Checked b flags half le := by
  rw [Batch.valid,Bool.and_eq_true,Bool.not_eq_true'] at ok
  refine ⟨ok.1,every fun f mem => TypedArrayFamily.visits_iff.mpr fun e seen =>
    every fun r yes => ?_⟩
  have each := (checked_all _ _).mp ok.2 e (Group.contains seen)
  exact invoke (flags:=flags) ((checked_all _ _).mp each r yes) (fun _ => off) mem le

namespace Read

def values : Reader Column := fun t => do
  let (xs,t) ← TypedSetGate.Read.literal 11 (← take [.lb] t)
  guard (xs.all fun x => match x with | .number _ | .big _ => true | _ => false)
  return (xs,t)

def mutableOnly : Parts := [.comma,.word "null",.comma,.lb,.str (ascii "immutable"),.rb,.rp,.semi]
def endAll : Parts := [.rc,.comma,.word "null"] ++ mutableOnly

def simple (f : Family) := if f = .big then Group.bigints else .numeric

def ctor : Parts := [.word "new",.word "TA",.lp,.word "makeCtorArg",.lp]
def call : Parts := [.dot,.word "sort",.lp]
def start (t : Tokens) : Option (Column × Tokens) := do
  let (xs,t) ← values (← take ctor t)
  return (xs,← take [.rp,.rp] t)

def alias (t : Tokens) : Option Batch := do
  let (f,t) ← TypedCallback.Read.family t
  let (xs,t) ← start (← take (binding "sample") t)
  let t ← take ([.semi] ++ binding "result" ++ [.word "sample"] ++ call ++ [.rp,.semi] ++
    same ++ [.word "sample",.comma,.word "result"]) t
  let (⟨.decimal 0,_,false⟩ :: t) ← take ([.word "result",.eq,.word "sample"] ++ call ++
    [.word "function",.lp,.rp,.lc,.word "return"]) (← finish t) | none
  let t ← finish (← take ([.semi,.rc,.rp,.semi] ++ same ++ [.word "sample",.comma,.word "result"]) t)
  let [] ← take endAll t | none
  let ys ← order (TypedArrays.Order.key (decide (f = .big))) xs
  return ⟨simple f,[⟨xs,.tie,ys⟩]⟩

def compare (x : String) (t : Tokens) : Option (Column × Tokens) := do
  let (ys,t) ← values (← take (TypedChange.Read.compare ++ [.word x,.comma]) t)
  return (ys,← finish t)

def repeated (t : Tokens) : Option Batch := do
  let (f,t) ← TypedCallback.Read.family t
  let (xs,t) ← start (← take [.word "let",.word "sample",.eq] t)
  let t ← take ([.semi,.word "let",.word "explicit",.eq,.word "sample"] ++ call ++
    [.word "undefined",.rp,.semi,.word "let",.word "implicit",.eq,.word "sample"] ++
    call ++ [.rp,.semi]) t
  let (ys,t) ← compare "explicit" t
  let (zs,t) ← compare "implicit" t
  let [] ← take endAll t | none
  guard (ys = zs)
  return ⟨simple f,[⟨xs,.again,ys⟩]⟩

end Read
end JsProof.Test262.TypedSort

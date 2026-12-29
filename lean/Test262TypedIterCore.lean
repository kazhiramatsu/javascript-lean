import Test262TypedIterCoreRun

/-!
Check each source observation using the full mutable helper roster.
For the empty-array reference the prototype comparison is immediate.
The trace case requires exactly the results ending in a done record.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedIterCore
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features)
open TypedArraySetup (factories)
open TypedArrayStates (Layout)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot Prepared)
open KeyedTable.Read (take word datum Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding family same finish nat)
open TypedSpecies (Input)
open TypedWindow (Roster roster)
open TypedRange (Lookup)
open TypedArrayBrands (Entry resolve)
open TypedArrays.Iter (Row Matches Trace Extends)
open Iteration.Indexed (Cells)

open IteratorIndexed (initial install base layout inherited reference parent)
open IteratorObjects (nextKey)
open StringScripts (World proto getter)
open TypedArrays.Iter (rows)

def verify (p : Program) :=
  (p.input.sample.check && decide (p.input.cells.length ≤ 10)) &&
  match p.expected with
  | none => true
  | some xs => decide (xs = rows p.kind 0 p.input.cells)

def Observed (p : Program) (a : Snapshot) : Prop :=
  match p.expected with
  | none => SameParent p.kind
  | some xs => Collected a p.kind p.input.cells xs

structure Visit (p : Program) (e : Element) (f : Factory) : Prop where
  selected : Lookup (method p.kind).key (method p.kind) (p.input.sample.request.layout e f)
    (p.input.sample.record e f).capacity
  ran : ∀ le, ∃ mem, Prepared p.input.sample e f le mem ∧
    Observed p (p.input.sample.snapshot e f le mem)

def Passed (p : Program) := Roster p.input.family (Visit p)

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  obtain ⟨pre,seen⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨checked,small⟩ := Bool.and_eq_true_iff.mp pre
  refine roster fun flags half e member f maker => ⟨lookup _ _ _,fun le => ?_⟩
  obtain ⟨mem,ready⟩ := TypedArrayIndex.prepared (flags:=flags) (half:=half)
    (k:=e) (f:=f) checked member maker le
  refine ⟨mem,ready,?_⟩
  unfold Observed
  cases out : p.expected <;> rw [out] at seen
  · exact same_parent p.kind
  · have eq := of_decide_eq_true seen
    cases eq
    exact collected (src:=p.input) p.kind (of_decide_eq_true small) ready

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedIterCore

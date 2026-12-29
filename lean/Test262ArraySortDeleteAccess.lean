import Test262ArraySortDeleteImage
import Test262TypedArrayDeleteRemove
import Test262TypedSpan

/-!
A length getter overrides the inherited getter without changing
integer-index validity. The accessor is installed through ordinary
ToPropertyDescriptor and DefineOwnProperty. Integer reads still use
the current typed-array witness. The strict deletion operation first
computes the integer-indexed Boolean and only then throws.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySortDelete
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Fixed SetRead)
open TypedArrayResize (format)
open DataViews (Bytes zeros)
open Resizable (Block Resize resized)
open IteratorResize (Buffer Image owner extent span)
open IteratorResizeEdit (unpackCells memory)
open TypedSortResize (full writes Writes numbers)
open IteratorResizeCallback (cells)
open ForOf.Resize (scalar conversion load)
open Assign (indexKey lengthKey)
open ArraySortPair (data)
open TypedArrays.Order (Query)
namespace View
set_option exponentiation.threshold 4096
open IteratorResizeEdit (Memory base)
open IteratorCells.Id (mapFn)

def descriptor := owner+1
def getter := owner+2
def setter := owner+3
def desc : Object :=
  let d := Object.put {} Properties.Field.getter.key (.fresh (.object getter))
  d.put Properties.Field.setter.key (.fresh (.object setter))
def fields : Properties.Fields := {getter := some (some getter),setter := some (some setter)}
def actor : Calls Buffer := fun fn receiver args h =>
  if fn = getter ∧ receiver = .object owner ∧ args = [] then (.normal (data 4),h)
  else (.typeError,h)

def hooks : Properties.Hooks Buffer :=
  ⟨actor,fun _ i => decide (i = getter ∨ i = setter)⟩

def raw (s : Buffer) : Memory :=
  ⟨List.append (memory s).nodes [desc,{},{}],s⟩
def realm (s : Buffer) : Memory :=
  (raw s).setNode owner (Object.put {} lengthKey (.accessor (some getter) (some setter) false false))

structure Overridden (s : Buffer) : Prop where
  ordinary : TypedArrayIndex.Classified lengthKey .ordinary
  describe : Properties.Converts hooks descriptor (raw s).nodes.length (raw s) {} Properties.order
    (.normal fields,raw s)
  define : Properties.Applies .object (raw s) owner lengthKey fields (.normal (.object owner),realm s)
  read : Get actor (realm s) owner lengthKey (.object owner) (realm s).nodes.length
    (.normal (data 4),realm s)

theorem overridden (s : Buffer) : Overridden s :=
  ⟨TypedArrayIndex.classified_iff.mp rfl,Properties.convert_iff.mp rfl,
    Properties.applyOne_iff.mp rfl,get_iff.mpr rfl⟩

def lookup (h : Memory) (i : Nat) (k : Key) :=
  if k = lengthKey then Objects.get actor h i k (.object i) h.nodes.length
  else (base full false).get h i k

def remove (h : Memory) (i : Nat) (k : Key) : Option (Outcome Buffer Unit) := do
  let present ← IteratorResizeEdit.existsAt full false h i k
  return Outcome.map (fun _ => ()) (Deletion.enforce true (.normal (!present),h))

def range : ArrayRange.Ops Buffer :=
  let a := IteratorResizeEdit.ops full false
  {a with edit := {a.edit with base := {a.edit.base with get := lookup},erase := remove}}

def ops : ArraySort.Ops Buffer where
  range := range
  comparison _ cb := if cb = .object mapFn then some (some numeric.keyer) else none

def request : ArraySort.Request := ⟨.sort,.object owner,.object mapFn⟩
def plan : ArraySort.Plan := ⟨.sort,owner,owner,4,numeric.keyer⟩

theorem capture :
    ArraySort.prepare ops (realm before) request = some (.normal plan,realm before) ∧
    ArraySort.Visits ops plan (realm before) 0 [] (.normal initial,realm before) 4 := by
  have ok : ArraySort.scan ops plan (realm before) 0 [] 4 =
      some (.normal initial,realm before) := by kernel_rfl
  obtain ⟨n,steps,_⟩ := ArraySort.scan_iff.mp ok
  have count : n = 4 := ArraySort.normal_count steps
  cases count
  exact ⟨rfl,steps⟩

def snapshot (e : Element) (le : Bool) (b : Block) : TypedArrayIndex.Snapshot :=
  ⟨full.record e b,le,b.data⟩

structure Entries (e : Element) (le : Bool) (b : Block) : Prop where
  valid : (full.record e b).length = some 2
  read : TypedSortResize.Reads full before e le (active e b) 0 [2,1]
  absent2 : (snapshot e le b).descriptor (.ofNat 2) = none
  absent3 : (snapshot e le b).descriptor (.ofNat 3) = none

theorem entries {e : Element} {le : Bool} {b : Block} (start : Current e le before b) :
    Entries e le b := by
  have size : (full.record e b).length = some 2 := IteratorResize.measured start.bytes
  refine ⟨size,TypedSortResize.read start.bytes (i:=0) (n:=2) (by decide),
    TypedSpan.absent (by decide) ?_,TypedSpan.absent (by decide) ?_⟩
  all_goals change ¬ _ < (full.record e b).length.getD 0
  all_goals rw [size];decide

end View
end JsProof.Test262.ArraySortDelete

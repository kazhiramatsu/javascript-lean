import Test262TypedRABSetSourceNumbers
import ObjectArrayCreate

/-!
Dense temporary array branch for SetTypedArrayFromArrayLike.
The temporary is projected to object 0. Its own properties answer
every read, so its prototype can be omitted. The receiver is a
distinct typed-array object. No getters or user conversions occur.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABSetSource
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Species (big)
open TypedArrayResize (format)
open TypedArrayIndex (Snapshot exactCell Filled)
open TypedSetCopy (Contents)
open TypedCtorCopy (readAt)
open DataViews (Bytes zeros)
open ForOf.Resize (scalar conversion)
open ByteConversions (Column atIndex)
open IteratorResizeEdit (cell pack unpackCells)
open IteratorResize (Buffer Region Image Name owner extent)
open IteratorRegrow (Views)
open IteratorStable (Setup)
open Resizable (Block)
open TypedRABOrigin (Cells Sampled Compared values column below)

open TypedArrays.Transfer (scalarOffset Runs rawOps remote Present offset_normal target_live bad_source)
open TypedSetCopy (slots load Pair)
open TypedSetTables (Transferred)

namespace Dense

open TypedArrays.Transfer (Context Ops Info End Step typed action choose dispatch)
open TypedArrayIndex (region converted)

def slots (ys : Column) : Arrays.Slots := ys.map (fun x => some (.primitive x))
def object (ys : Column) := Arrays.build none ys.length (slots ys)
def state (ys : Column) (h : Bytes) : Heap Bytes := ⟨[object ys],h⟩

def context (w : Witness) (x : Option Nat) : Context := ⟨.object w.id,.object 0,offset x⟩

def write (w : Witness) (le : Bool) (h : Heap Bytes) (i j : Nat) (v : V) :
    Option (Outcome Bytes Unit) := do
  guard (i = w.id)
  let .primitive y := v | none
  let (code,_) ← (format w.view.element).encode (converted w.view.element y)
  return (.normal (),{h with extra:=(region w le j).write code h.extra})

def ops (w : Witness) (le : Bool) : Ops Bytes where
  has i := decide (i = w.id)
  info _ i := if i = w.id then w.length.map (fun n => ⟨n,big w.view.element⟩) else none
  calls _ _ _ h := (.typeError,h)
  toNumber h v := (scalarOffset v).map (fun n => (.normal n,h))
  box h v := match v with | .object id => some (.normal id,h) | _ => none
  put := write w le
  copy _ _ _ _ _ := none

variable {w : Witness} {le : Bool} {i j k n : Nat} {ys : Column} {v : Datum}
  {h : Bytes} {x : Option Nat}

theorem literal (small : ys.length ≤ 10) : Arrays.literal none (slots ys) = some (object ys) := by
  have size : (slots ys).length = ys.length := List.length_map _
  rw [Arrays.literal,size,ite_eq_left (Nat.le_trans small (by decide))]
  rfl

theorem read_length (call : Calls Bytes) (ys : Column) (h : Bytes) :
    Get call (state ys h) 0 Assign.lengthKey (.object 0) (state ys h).nodes.length
      (.normal (.primitive (.number (.ofNat ys.length))),state ys h) :=
  ⟨_,.own (o:=object ys) (n:=0) rfl
    (show (object ys).own Assign.lengthKey = some (Arrays.lengthDesc ys.length true) from rfl),.data⟩

theorem slot (hit : atIndex ys i = some v) : Arrays.slot (slots ys) i = some (.primitive v) := by
  induction ys generalizing i with
  | nil => cases hit
  | cons x xs ih =>
    cases i with
    | zero => cases hit;rfl
    | succ i => exact ih hit

theorem got (call : Calls Bytes) (h : Bytes) (small : ys.length ≤ 10)
    (hit : atIndex ys i = some v) :
    Get call (state ys h) 0 (Assign.indexKey i) (.object 0) (state ys h).nodes.length
      (.normal (.primitive v),state ys h) := by
  have size : ys.length ≤ Arrays.maxLength := Nat.le_trans small (by decide)
  have active := TypedArrayIndex.in_range.mp ⟨_,hit⟩
  have owned := Arrays.literal_slot (literal small) i (Nat.lt_of_lt_of_le active size)
  rw [slot hit] at owned
  exact ⟨_,.own (o:=object ys) (n:=0) rfl owned,.data⟩

theorem saved {word : Nat} {nan : Bool}
    (code : (format w.view.element).encode (converted w.view.element v) = some (word,nan)) :
    (ops w le).put (state ys h) w.id i (.primitive v) =
      some (.normal (),state ys ((region w le i).write word h)) := by
  change write w le (state ys h) w.id i (.primitive v) = _
  rw [write,guard,ite_eq_left (Eq.refl w.id)]
  change ((format w.view.element).encode (converted w.view.element v)).bind _ = _
  rw [code]
  rfl

theorem target (w : Witness) (le : Bool) (x : Option Nat) :
    typed (ops w le).has (context w x).receiver = some w.id := by
  change (if decide (w.id = w.id) then some w.id else none) = _
  rw [ite_eq_left (decide_eq_true rfl)]

theorem size (len : w.length = some n) (le : Bool) (ys : Column) (h : Bytes) :
    (ops w le).info (state ys h) w.id = some ⟨n,big w.view.element⟩ := by
  change (if w.id = w.id then w.length.map _ else none) = _
  rw [ite_eq_left rfl,len];rfl

theorem shift (w : Witness) (le : Bool) (x : Option Nat) (ys : Column) (h : Bytes) :
    (ops w le).toNumber (state ys h) (context w x).offset = some (.normal (numeric x),state ys h) := by
  change (scalarOffset (offset x)).map _ = _
  rw [argument];rfl

end Dense
end JsProof.Test262.TypedRABSetSource

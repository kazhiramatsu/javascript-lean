import Test262TypedRABSetTargetStorage
import Test262TypedRABSetSourceAcquire
import Test262TypedRABSetTargetCodec

/-!
Only the BigInt receivers iterate the source array. The cursor's
two data observations are proved against the own length and element
descriptors. Each next result is freshly allocated. The BigInt call
uses exact integer units and the push plan appends one item.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABSetTarget
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Species (big)
open TypedArrayResize (format)
open TypedArrayIndex (Snapshot exactCell Filled region)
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
open TypedRABSetSource (entries entry replace replace_length toIndex offset numeric)

open TypedRABSetSource (width)
open TypedRABOrigin (Compared)

open Iteration
open TypedRABSetSource (Push push)
open TypedRABSetSource.Dense (object literal slot)

def numbers (xs : Packet) := entries .uint8 xs

namespace Input

abbrev Level := Indexed.World Unit
def layout : Indexed.Layout := ⟨1,2⟩
def calls : Calls Unit := fun _ _ _ h => (.typeError,h)
def start (ys : Column) := Indexed.start (S:=Unit) ⟨[object ys,{},{}],()⟩ 0 .value

def ops (ys : Column) : Indexed.Ops Unit where
  proto := layout
  length h _ := some (ys.length,h)
  element h _ i := (atIndex ys i).map fun x => (.primitive x,h)

def Size (w : Level) (n : Nat) :=
  Get calls w.heap 0 Assign.lengthKey (.object 0) 1
    (.normal (.primitive (.number (.ofNat n))),w.heap)
def Item (w : Level) (i : Nat) (x : V) :=
  Get calls w.heap 0 (Assign.indexKey i) (.object 0) 1 (.normal x,w.heap)

inductive Converted (ys : Column) : Level → Column → Prop where
  | done : Size w ys.length →
      Indexed.Step (ops ys) w (Indexed.finish layout (Indexed.stopped w)) → Converted ys w []
  | more : Size w ys.length → Item w w.cursor.index x →
      Indexed.Step (ops ys) w out →
      IteratorResult.Created w.heap layout.object x false out.1 out.2.heap →
      BigIntConversion.Called x (.value z) → Push w.cursor.index (.big z) →
      Converted ys out.2 tail → Converted ys w (.big z :: tail)

variable {ys : Column} {xs : Packet} {h : Heap Unit} {d : Element} {i : Nat}

theorem measure (node : h.node 0 = some (object ys)) (i : Nat) :
    Size ⟨h,⟨some 0,.value,i⟩⟩ ys.length :=
  ⟨_,.own (d:=Arrays.lengthDesc ys.length true) node rfl,.data⟩

theorem fetch (node : h.node 0 = some (object ys)) (small : ys.length ≤ 10)
    {v : Datum} (hit : atIndex ys i = some v) :
    Item ⟨h,⟨some 0,.value,i⟩⟩ i (.primitive v) := by
  have active := TypedArrayIndex.in_range.mp ⟨_,hit⟩
  have owned := Arrays.literal_slot (literal small) i
    (Nat.lt_of_lt_of_le active (Nat.le_trans small (by decide)))
  rw [slot hit] at owned
  exact ⟨_,.own node owned,.data⟩

set_option exponentiation.threshold 4096 in
theorem cast {n : Nat} (small : n < 46) :
    BigIntConversion.Called (.primitive (.number (.ofNat n))) (.value n) := by
  apply BigIntConversion.Called.whole
  have fits : n ≤ 2^53 := Nat.le_trans (Nat.le_of_lt small) (by decide)
  rw [NumberOps.Exact,NumberOps.numerator,Number.natural_exact fits]
  rfl

theorem consume (family : big d = true) (node : h.node 0 = some (object ys))
    (small : ys.length ≤ 10) (safe : admitted xs = true)
    (size : i+xs.length = ys.length)
    (source : ∀ j x, atIndex (numbers xs) j = some x → atIndex ys (i+j) = some x) :
    Converted ys ⟨h,⟨some 0,.value,i⟩⟩ (entries d xs) := by
  have bound : ys.length ≤ ArraySearch.limit := Nat.le_trans small (by decide)
  induction xs generalizing h i with
  | nil =>
    exact .done (measure node i)
      (.exhausted (a:=0) (len:=ys.length) (u:=⟨h,⟨some 0,.value,i⟩⟩) rfl rfl
        bound (Nat.le_of_eq size.symm))
  | cons x tail ih =>
    rw [admitted,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at safe
    have hit : atIndex ys i = some (.number (.ofNat x)) := source 0 _ rfl
    have live := TypedArrayIndex.in_range.mp ⟨_,hit⟩
    let w : Level := ⟨h,⟨some 0,.value,i⟩⟩
    let v := Objects.Value.primitive (.number (.ofNat x))
    let u := Indexed.advance w i
    let out := Indexed.emit layout u v false
    have step : Indexed.Step (ops ys) w out := by
      refine .emit (a:=0) (len:=ys.length) (u:=w) rfl rfl bound live (.value ?_)
      change (atIndex ys i).map _ = _
      rw [hit];rfl
    have created := (Indexed.emitted layout u v false).2
    change Converted ys w (scalar d x :: entries d tail)
    rw [TypedRABSetSource.asBig family]
    refine .more (measure node i) (fetch node small hit) step created (cast safe.1)
      (push ..) (ih (i:=i+1) (h:=out.2.heap) (created.2.2.1 _ _ node) safe.2 ?_ ?_)
    · rw [Nat.add_assoc,Nat.add_comm 1];exact size
    intro j z found
    rw [Nat.add_assoc,Nat.add_comm 1]
    exact source (j+1) z found

end Input

inductive Prepared (d : Element) (xs : Packet) : Prop where
  | plain : big d = false → entries d xs = numbers xs → Prepared d xs
  | iterated : big d = true → Input.Converted (numbers xs) (Input.start (numbers xs))
      (entries d xs) → Prepared d xs

theorem prepared (d : Element) {xs : Packet} (small : xs.length ≤ 10) (safe : admitted xs = true) :
    Prepared d xs := by
  cases family : big d with
  | false =>
    refine .plain family ?_
    clear small safe
    induction xs with
    | nil => rfl
    | cons x tail ih =>
      change scalar d x :: entries d tail = scalar .uint8 x :: numbers tail
      rw [TypedRABOrigin.same_scalar (d:=.uint8) family,ih]
  | true =>
    have count : (numbers xs).length = xs.length := width .uint8 _
    exact .iterated family (Input.consume (i:=0) family rfl (Nat.le_trans (Nat.le_of_eq count) small)
      safe ((Nat.zero_add _).trans count.symm) (fun j z hit => by rw [Nat.zero_add];exact hit))
end JsProof.Test262.TypedRABSetTarget

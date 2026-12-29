import Test262TypedRABSetSourceTarget
import Test262TypedRABBatchGate
import ObjectArrayEnds

/-!
For-of on a typed view first calls %TypedArray%.prototype.values.
Validation at iterator creation is mandatory even when the view
would yield no items. Each successful next exposes the original
BigInt value to BigInt(s), followed by its append to the temporary.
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
open Iteration
open IteratorResize (HeapState Level here layout iterator fetch request)
open IteratorResizeEdit (exportCells)

def Push (i : Nat) (v : Datum) :=
  (ArrayEnds.insert 0 i i [.primitive v]).script =
    [.put 0 i (.primitive v),.resize 0 (i+1)]

theorem push (i : Nat) (v : Datum) : Push i v := ArrayEnds.push 0 i [.primitive v]

inductive Iterated (r : Region) (e : Element) (le : Bool) (b : Block) :
    Level → Nat → Column → Prop where
  | exhausted : IteratorResize.request r e le b current =
      some (.normal (Indexed.finish layout (Indexed.stopped current))) →
      Iterated r e le b current i []
  | next : IteratorResize.request r e le b current = some (.normal out) →
      IteratorResult.Created before layout.object x false out.1 out.2.heap →
      BigIntConversion.Called x (.value z) → Push i (.big z) →
      Iterated r e le b out.2 (i+1) tail →
      Iterated r e le b current i (.big z :: tail)

structure Acquired (r : Region) (e : Element) (le : Bool) (b : Block) (ys : Column) : Prop where
  validation : TypedRABBatch.validate r e b = .normal (r.record e b)
  inherited : IteratorIndexed.inherited (iterator .value).active (iterator .value).id = true
  loop : Iterated r e le b (iterator .value).active 0 ys

variable {e d : Element} {le : Bool} {r : Region} {s : Buffer} {b : Block} {i n : Nat}

theorem asBig (family : big e = true) (j : Nat) : scalar e j = .big (Int.ofNat j) := by
  rw [scalar,TypedRABOrigin.kind,family];rfl

theorem iterated (image : Image e le s b) (valid : r.length s.size = some n)
    (src : big e = true) (dstBig : big d = true)
    (i count : Nat) (ok : i+count = n) (h : HeapState) :
    Iterated r e le b (here h .value i) i
      (entries d (exportCells ⟨n,column r s⟩ i count)) := by
  have len := (IteratorResize.measured image).trans valid
  have bound := IteratorResize.limit image valid
  induction count generalizing i h with
  | zero =>
    refine .exhausted ?_
    exact (Indexed.view_normal rfl (Indexed.view_valid len)).mpr
      (.exhausted rfl (Indexed.view_measured len) bound (Nat.le_of_eq ok.symm))
  | succ k ih =>
    have lt : i < n := by rw [← ok];exact Nat.lt_add_of_pos_right (Nat.succ_pos k)
    let w := Indexed.advance (here h .value i) i
    let ops : Indexed.Ops StringScripts.State :=
      Indexed.fromView layout (r.record e b) (fetch r e le b)
    let y := column r s i
    let v := Objects.Value.primitive (.big (Int.ofNat y))
    have value : ForOf.Resize.load e le (r.offset+i) b = v := by
      have got := image.atIndex _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left lt _)
        (IteratorResize.room valid))
      rw [asBig src] at got
      exact got
    have read : ops.element w owner i = some (v,w) := by
      change some (ForOf.Resize.load e le (r.offset+i) b,w) = _
      rw [value]
    rw [exportCells]
    change Iterated r e le b _ i
      (scalar d y :: entries d (exportCells ⟨n,column r s⟩ (i+1) k))
    rw [asBig dstBig]
    refine .next ((Indexed.view_normal rfl (Indexed.view_valid len)).mpr
      (.emit rfl (Indexed.view_measured len) bound lt (.value read))) (IteratorResult.created _ _ _ _)
      (.other (fun _ h => by unfold v at h; cases h) .bigint) (push ..) ?_
    exact ih (i+1) (by rw [Nat.add_assoc,Nat.add_comm 1];exact ok)
      (Indexed.emit layout w v false).2.heap

theorem acquired (image : Image e le s b) (valid : r.length s.size = some n)
    (src : big e = true) (dstBig : big d = true) :
    Acquired r e le b (entries d (values (column r s) n)) :=
  ⟨(TypedRABBatch.validated image valid).1,(IteratorResize.borrowed .value).2.1,
    iterated image valid src dstBig 0 n (Nat.zero_add _) (iterator .value).active.heap⟩
end JsProof.Test262.TypedRABSetSource

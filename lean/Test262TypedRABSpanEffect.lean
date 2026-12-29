import Test262TypedRABSpanRead
import Test262TypedRABWindowExecution
import Test262TypedGetterObserve

/-!
Capture the original typed-array witness, the index arguments and the
resulting buffer of the valueOf call as a single preparation step. The
species constructor that follows must use that resulting buffer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABSpan
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Window (Request Method Span Prepared)
open DataViews (Bytes zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Image Region owner extent)
open IteratorResizeCallback (State Memory cells normalize emitted)
open IteratorSearch (Edit start update argument)
open ArrayEdit (relative)
open ArraySearch (truncate)

open IteratorResize (written Fill)
open TypedRABWindow (sub output target Choice Construct Equal)
open TypedArrays.Region (Constructed Fault)
open TypedSpecies (resultId)
open TypedRABCallback (choose)

def capacity (n : Nat) (e : Element) := DataViews.toIndex (.ofNat (n*e.bytes)) =
  .ok (n*e.bytes)

theorem indexed {n : Nat} (small : n ≤ 8) (e : Element) : capacity n e :=
  DataViews.index_natural (Nat.le_trans (Nat.mul_le_mul_right e.bytes small)
    (by cases e <;> decide))

def readLength (r : Region) (e : Element) (b : Block) (n : Nat) :=
  let v := r.view e
  TypedGetter.Returned ⟨e,v.offset,v.fixed⟩ (.live b.size) .length (TypedArrayBrands.number n)

theorem lengthRead {s : Buffer} {r : Region} {e : Element} {le : Bool} {b : Block}
    (image : Image e le s b) : readLength r e b (cells r s) := by
  apply TypedArrayStates.inherited_getter (result:=.returned (TypedArrayBrands.number (cells r s)))
  change some (TypedArrayBrands.Observation.returned
    (TypedArrayBrands.number ((r.record e b).length.getD 0))) = _
  rw [IteratorResizeCallback.length_read image]

structure Effect (m : Method) (r : Region) (s : Buffer) (p : Side) (a : Edit)
    (e : Element) (le : Bool) (b t : Block) : Prop where
  measured : (r.record e b).length = r.length s.size
  getter : p = .first .length → readLength r e b (cells r s)
  setup : Prepared (ops a) (r.record e b) (request m (cells r s) p) start
    (.normal (cut m r.count (cells r s) a p),update start)
  changed : Converted a
  numeric : capacity a.size e
  resize : Resizable.Resize 0 b (a.size*e.bytes) true (true,t)
  memory : Image e le (s.after a.size) t

theorem transition {s : Buffer} {r : Region} {e : Element} {le : Bool} {b : Block}
    {a : Edit} {m : Method} (image : Image e le s b) (small : a.size ≤ 8)
    (valid : m = .slice → (r.length s.size).isSome = true)
    (p : Side) : ∃ t, Effect m r s p a e le b t := by
  have count : TypedArrays.Window.snapshot (r.record e b) m = some (cells r s) := by
    cases kind : m with
    | subarray => rw [TypedArrays.Window.snapshot,IteratorResize.measured image];rfl
    | slice =>
      have good := valid kind
      rw [TypedArrays.Window.snapshot,IteratorResize.measured image,cells]
      cases eq : r.length s.size with
      | none => rw [eq] at good;cases good
      | some n => rfl
  obtain ⟨t,move,post⟩ := image.change small
  exact ⟨t,IteratorResize.measured image,fun _ => lengthRead image,prepared count a p,
    IteratorSearch.valueOf a,indexed small e,move,post⟩
end JsProof.Test262.TypedRABSpan

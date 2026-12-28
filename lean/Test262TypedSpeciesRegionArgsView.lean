import Test262TypedSpeciesDefaultTransfer

/-!
ECMA-262 (2025) §23.2.3.30 steps 10–16. For subarray(1) on a nonempty
full view, compute the byte offset independently of the expected offset.
An absent end argument preserves a tracking view, including when the
only remaining element was skipped. The species body explicitly forwards
all three formal values to the concrete typed-array constructor.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSpeciesRegionArgs
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (targetId callbackId firstId secondId target)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take word text datum Reader Atom)
open Assignments (ascii)
open TypedCallback (Call Check Query)
open TypedCallback.Read (family named finish raises simple same method checks logInit
  expected binding index logTest ret close)

open TypedArrays.Species (Arguments Produced)
open TypedArrayStates (Layout)
open TypedArrayFamily (Family)
open TypedCallback (Parts compatible)
open TypedCallback.Read (nat create)
open SpeciesConstructor (ctorKey Selected)
open TypedArrays (Witness)
open TypedSpecies (Input Memory Edit Site Failure Changed Began Complete request kept
  sourceBuffer outputBuffer resultId original selection initial)
open TypedSpecies.Read (ctor box species define input literal endAll endPass)
open TypedArrays.Species (Sufficient)
open TypedSpecies (customId symbol)
open TypedArraySetup (tracks)
open TypedArrays.Species (number)

def region (src : Witness) (len : Nat) : Arguments :=
  let first := min 1 len
  let offset := src.view.offset + first * src.view.element.bytes
  .region src.view.buffer offset (if src.view.fixed.isSome then some (len-first) else none)

def count (auto : Bool) (n : Nat) : Option Nat :=
  if auto then none else some n

def selected (k : Element) (auto : Bool) (n : Nat) :=
  Arguments.region sourceBuffer k.bytes (count auto n)

def sliced (k : Element) (auto : Bool) (n : Nat) : Witness :=
  ⟨resultId,⟨k,sourceBuffer,k.bytes,count auto n⟩,.live ((n+1)*k.bytes)⟩

theorem sliced_length (k : Element) (auto : Bool) (n : Nat) :
    (sliced k auto n).length = some n := by
  have total : (n + 1) * k.bytes = k.bytes + n * k.bytes := by
    rw [Nat.succ_mul,Nat.add_comm]
  cases auto
  · have fits : (sliced k false n).view.Fits ((n+1)*k.bytes) :=
      (TypedArrays.fixed_iff (count:=n) rfl).mpr (Nat.le_of_eq total.symm)
    exact TypedArrays.live_length (i:=resultId) fits
  · have inside : (sliced k true n).view.offset ≤ (n+1)*k.bytes := by
      rw [total]
      exact Nat.le_add_right _ _
    refine (TypedArrays.tracking_length (i:=resultId) rfl inside).trans ?_
    change some (((n + 1)*k.bytes-k.bytes)/k.bytes) = some n
    rw [Nat.succ_mul,Nat.add_sub_cancel,Nat.mul_div_cancel _ k.positive]

def expected (k : Element) (resizable : Bool) (n : Nat) : List V :=
  if resizable then [.object sourceBuffer,number k.bytes]
  else [.object sourceBuffer,number k.bytes,number n]

theorem arguments (k : Element) (auto : Bool) (n : Nat) :
    (selected k auto n).values = expected k auto n := by
  cases auto <;> rfl

variable {a : Input} {k : Element} {f : Factory} {n : Nat}
  {le : Bool} {mem : DataViews.Bytes}

theorem region_of_length (size : a.cells.length = n+1) :
    region (original a k f) a.cells.length = selected k (tracks f) n := by
  change Arguments.region sourceBuffer (0 + min 1 a.cells.length * k.bytes)
    (if (count (tracks f) a.cells.length).isSome then
       some (a.cells.length - min 1 a.cells.length) else none) = _
  rw [size,Nat.min_eq_left (Nat.succ_le_succ (Nat.zero_le n)),Nat.one_mul,Nat.zero_add]
  cases tracks f <;> rfl

structure Requested (a : Input) (k : Element) (f : Factory) (n : Nat) : Prop where
  method : TypedSpecies.Inherited (a.sample.request.layout k f) .subarray
  width : TypedArrayFamily.own k .constructor (.named "BYTES_PER_ELEMENT") =
    some (.data (number k.bytes) false false false)
  live : (original a k f).length = some (n+1)
  computed : region (original a k f) a.cells.length = selected k (tracks f) n
  sameBuffer : (sliced k (tracks f) n).view.buffer = (original a k f).view.buffer
  capacity : (sliced k (tracks f) n).capacity = (original a k f).capacity
  valid : (sliced k (tracks f) n).length = some n

theorem requested (ready : Prepared a.sample k f le mem) (size : a.cells.length = n+1) :
    Requested a k f n := by
  refine ⟨TypedSpecies.lookup _ _,rfl,?_,region_of_length size,rfl,?_,sliced_length ..⟩
  · exact (TypedSpecies.length ready).trans (congrArg some size)
  · change TypedArrays.Capacity.live ((n+1)*k.bytes) = .live (a.cells.length*k.bytes)
    rw [size]
end JsProof.Test262.TypedSpeciesRegionArgs

import Test262TypedSetBigIntRead

/-!
ECMA-262 2025 §§7.1.13–16, 21.3.2.27 and 23.2.3.26.2.
Retain the exact pre-store integer. The actual view then narrows it
through its byte format. This applies to every integer. An uncertain
Number result of Math.pow can never become an implicit BigInt.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetBigInt
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout targetId target bufferId)
open TypedArrayIndex (Sample Prepared)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedArrays.Transfer (Context End Ops Runs Status Info Phase)

open Assign (lengthKey indexKey)

open TypedSetGate (Lookup lookup)
open TypedArraySetup (Request Detached)
open TypedArrays.Transfer (branded inspect inspect_iff)
open TypedArrays (Capacity Slots Observe)
open TypedSetStore (Edit Edits image Hooks Concrete Representative)
open TypedStaticStore (record)
open TypedSetGate (isBig)
open TypedSetGate.Read (create literal endOf)

open TypedSetPrimitive (State Memory)
open TypedColumn (lane)

set_option exponentiation.threshold 4096
open DataViews (Format residue)
open TypedArrayResize (format)

def unsigned (x : Int) := x % (2^64 : Int)
def signed (x : Int) :=
  let u := unsigned x
  if u ≥ 2^63 then u - 2^64 else u

theorem narrow_unsigned (x : Int) :
    lane .bigUint64 (.big x) = some (.big (unsigned x)) := by
  refine TypedColumn.lane_iff.mpr (.primitive (d:=.big x) (n:=residue 8 x) (flagged:=false) rfl rfl ?_)
  exact Format.from_residue .bigUint64 x

theorem narrow_signed (x : Int) :
    lane .bigInt64 (.big x) = some (.big (signed x)) := by
  refine TypedColumn.lane_iff.mpr (.primitive (d:=.big x) (n:=residue 8 x) (flagged:=false) rfl rfl ?_)
  change Format.bigInt64.fromWord (residue Format.bigInt64.width x) = _
  rw [Format.from_residue,Format.signed_interpret rfl]
  change Objects.Value.primitive (.big (unsigned x -
    ((if unsigned x ≥ 2^63 then 2^64 else 0 : Nat) : Int))) = .primitive (.big (signed x))
  by_cases high : unsigned x ≥ 2^63
  · rw [signed,ite_eq_left high,ite_eq_left high];rfl
  · rw [signed,ite_eq_right high,ite_eq_right high,Int.natCast_zero,Int.sub_zero]

def initialCells (n : Nat) : Column := List.replicate n (.big 0)

def source (xs : List V) : Object := Arrays.build (some 0) xs.length (xs.map some)

def start (xs : List V) (old : Edits) : Memory :=
  let h := TypedSetPrimitive.initial
  {h with nodes:=h.nodes ++ [source xs],extra:={h.extra with edits:=old}}

def context : Context := ⟨target,.object TypedSetPrimitive.initial.nodes.length,.undef⟩

def ops (e : Element) (n : Nat) :=
  TypedSetPrimitive.machine (lane e) .big n

def run (e : Element) (n : Nat) (xs : List V) (old : Edits) :=
  TypedArrays.Transfer.run context (ops e n) 32 (start xs old) .start

def numSource (x : Number) : List V := [.primitive (.number x)]

theorem number_rejected (e : Element) (n : Nat) (positive : 0 < n)
    (x : Number) (old : Edits) :
    Runs context (ops e n) (start (numSource x) old) .start
      ⟨.put 0,.typeError,start (numSource x) old⟩ := by
  let h := start (numSource x) old
  let range := TypedArrays.Transfer.Frame.range targetId ⟨n,true⟩ (some 0) (.ordinary 7) 1
  have next : TypedArrays.Transfer.tick context (ops e n) h range =
      some (.read targetId 0 7 0 1,h) := by
    unfold range TypedArrays.Transfer.tick
    rw [TypedArrays.Transfer.action,TypedArrays.Transfer.choose]
    rw [ite_eq_right (Nat.not_lt_of_ge positive)]
    rfl
  refine .next (t:=h) (q:=.offset targetId) (TypedArrays.Transfer.tick_iff.mp rfl) ?_
  refine .next (t:=h) (q:=.target targetId (some 0)) (TypedArrays.Transfer.tick_iff.mp rfl) ?_
  refine .next (t:=h) (q:=.source targetId ⟨n,true⟩ (some 0)) (TypedArrays.Transfer.tick_iff.mp rfl) ?_
  refine .next (t:=h) (q:=.getLength targetId ⟨n,true⟩ (some 0) 7) (TypedArrays.Transfer.tick_iff.mp rfl) ?_
  refine .next (t:=h) (q:=.length targetId ⟨n,true⟩ (some 0) 7 (num 1)) (TypedArrays.Transfer.tick_iff.mp rfl) ?_
  refine .next (t:=h) (q:=range) (TypedArrays.Transfer.tick_iff.mp rfl) ?_
  refine .next (TypedArrays.Transfer.tick_iff.mp next) ?_
  refine .next (t:=h) (q:=.put targetId 0 7 0 0 (.primitive (.number x))) (TypedArrays.Transfer.tick_iff.mp rfl) ?_
  exact .next (q:=.stop (.put 0) .typeError) (TypedArrays.Transfer.tick_iff.mp rfl) .stop

theorem power (e : Element) (n : Nat) (positive : 0 < n) (old : Edits)
    (pow : Number → Number → Number) :
    let xs := numSource (pow (.ofNat 2) (.ofNat 63))
    Runs context (ops e n) (start xs old) .start ⟨.put 0,.typeError,start xs old⟩ :=
  number_rejected e n positive _ old
end JsProof.Test262.TypedSetBigInt

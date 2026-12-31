import Test262SmTypedWrap
import ObjectTypedRegion
import ObjectBufferSlots
import Test262CompoundNumbers

/-!
The shared wrapper uses explicit byteOffset and length, a fresh fixed SharedArrayBuffer, and the wrapper as newTarget. Validate the actual Number multiplication in each assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedAcross
open Objects
open Values (Text Number Datum)
open GeneratorMeta (V key str flag num unpack repack guarded ascii)
open TypedArrays (Witness Element)
open TypedArrays.Species (big)
open TypedArrays.Construction (Initialized)
open TypedArrays.Copy (Path geometry target)
open TypedArrays.Transfer (Copied lane)
open TypedCtorCopy (destination readAt Converted)
open TypedArrayIndex (Filled region converted exactCell Snapshot)
open TypedArrayResize (format)
open ByteConversions (atIndex)
open DataViews (Bytes)
open SmTypedShell (Ctor roster Group)
open FunctionNew (Store deny)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open SmSuperSpread (number)


open TypedArrays.Region (Constructed)
open SmTypedClone (Payload Accepted)
open Buffers (Slots sizeValue)
open Compound.ArithmeticNumber (product)
open DataViews (index_natural toIndex)

-- The helper first builds a normal same-element donor, then constructs a
-- shared view over an equally large new block at byte offset zero.
def view (e : Element) (n tag : Nat) : Witness :=
  (geometry n).witness e tag

def block (shared : Bool) (size : Nat) : Slots :=
  if shared then .shared size none else .array size none

def layout (e : Element) (n tag : Nat) : TypedArrays.Region.Input Unit :=
  ⟨e,tag+1,true,(fun s => (.ok 0,s)),some (fun s => (.ok n,s)),fun _ => .live (n*e.bytes)⟩

def fits (e : Element) (n : Nat) : Bool := decide (n*e.bytes < 2^53) &&
  decide (product (.ofNat n) (.ofNat e.bytes) = some (.ofNat (n*e.bytes)))

structure Fits (e : Element) (n : Nat) : Prop where
  small : n*e.bytes < 2^53
  actual : product (.ofNat n) (.ofNat e.bytes) = some (.ofNat (n*e.bytes))

theorem fits_iff {e n} : fits e n = true ↔ Fits e n := by
  rw [fits,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.small,h.actual⟩⟩

def Width (e : Element) (n : Nat) (shared : Bool) :=
  TypedCtorCopy.LengthRead e n ∧
  Slots.create shared (n*e.bytes) none = some (block shared (n*e.bytes)) ∧
  Buffers.inspect (.byteLength shared) (some (block shared (n*e.bytes))) =
    .normal (sizeValue (n*e.bytes)) ∧
  Buffers.inspect (.byteLength (!shared)) (some (block shared (n*e.bytes))) = .typeError ∧
  product (.ofNat n) (.ofNat e.bytes) = some (.ofNat (n*e.bytes))

theorem width {e n} (ok : Fits e n) (shared : Bool) : Width e n shared := by
  refine ⟨TypedCtorCopy.measured _ _,?_,?_,?_,ok.actual⟩
  · unfold Slots.create
    rw [ite_eq_left (show n*e.bytes ≤ (none : Option Nat).getD (n*e.bytes) ∧
      (none : Option Nat).getD (n*e.bytes) < 2^53 from ⟨Nat.le_refl _,ok.small⟩)]
    rfl
  · cases shared <;> rfl
  · cases shared <;> rfl

theorem bound (e : Element) {n} (small : n ≤ 4096) :
    toIndex (.ofNat n) = .ok n ∧ toIndex (.ofNat (n*e.bytes)) = .ok (n*e.bytes) := by
  have cap : n*e.bytes ≤ 4096*8 :=
    Nat.mul_le_mul small (by cases e <;> decide)
  exact ⟨index_natural (Nat.le_trans small (by decide)),index_natural (Nat.le_trans cap (by decide))⟩

structure Attached (e : Element) (n tag : Nat) : Prop where
  capacity : Width e n true
  offset : toIndex (.ofNat 0) = .ok 0
  count : toIndex (.ofNat n) = .ok n
  size : toIndex (.ofNat (n*e.bytes)) = .ok (n*e.bytes)
  construct : Constructed (layout e n tag) tag () (.ok (view e n tag),())
  buffer : (view e n tag).view.buffer = tag + 1
  length : (view e n tag).length = some n
  byteLength : (view e n tag).byteLength = n * e.bytes
  byteOffset : (view e n tag).byteOffset = 0

theorem attach {n e} (size : n ≤ 4096) (ok : Fits e n) (tag : Nat) :
    Attached e n tag := by
  have len : (view e n tag).length = some n := (geometry n).live e tag
  refine ⟨width ok true,rfl,(bound e size).1,(bound e size).2,?_,rfl,len,?_,?_⟩
  · refine .aligned (start:=0) rfl (Nat.zero_mod _)
      (.supplied (n:=n) rfl rfl (.success (size:=n*e.bytes) rfl (.explicit ?_)))
    exact Nat.zero_add _ ▸ Nat.le_refl _
  · rw [Witness.byteLength,len]; rfl
  · unfold Witness.byteOffset
    split <;> rfl

end JsProof.Test262.SmTypedAcross

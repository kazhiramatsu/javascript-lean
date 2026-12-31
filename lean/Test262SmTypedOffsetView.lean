import Test262SmTypedOffsetDefault
import Test262SmTypedAcrossWrapper
import Test262TypedCtorBufferObserve

/-!
A constructor over an existing fixed buffer at an arbitrary aligned offset. The identity-free projection for built-in getters keeps the element type, byte offset, requested count and full backing size.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedOffset
open Objects
open Values (Number Datum)
open GeneratorMeta (flag key num V unpack repack guarded)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take)
open TypedArrayStates (target targetId bufferId Layout)
open TypedArrays (Element Witness)
open TypedColumn (Writes Normalized)
open ByteConversions (Column atIndex)
open DataViews (Encoding Update Admits History replay)
open TypedArrayIndex (Snapshot region)
open SmTypedShell (Ctor roster)
open SmTypedClone (Each each_iff numeric)

open SmTypedDense (Numeric Completed blank)
open SmTypedSeries (cell)
open TypedArrays.Region (Constructed)
open DataViews (Bytes zeros Span Stores toIndex)
open SmTypedAcross (Width Fits)


def projected (e : Element) (off len : Nat) : Layout := ⟨e,off,some len⟩

def view (e : Element) (count off n id backing : Nat) : Witness :=
  ⟨id,⟨e,backing,off,some n⟩,.live (count*e.bytes)⟩

def request (e : Element) (count off n backing : Nat) : TypedArrays.Region.Input Unit :=
  ⟨e,backing,true,fun s => (.ok off,s),some (fun s => (.ok n,s)),
    fun _ => .live (count*e.bytes)⟩

structure Region (e : Element) (count off n id backing : Nat) : Prop where
  first : toIndex (.ofNat off) = .ok off
  length : toIndex (.ofNat n) = .ok n
  bytes : toIndex (.ofNat (count*e.bytes)) = .ok (count*e.bytes)
  construct : Constructed (request e count off n backing) id ()
    (.ok (view e count off n id backing),())
  fit : (projected e off n).view.Fits (count*e.bytes)
  size : (view e count off n id backing).length = some n
  start : (view e count off n id backing).byteOffset = off
  span : (view e count off n id backing).byteLength = n*e.bytes
  getters : TypedCtorBuffer.Reads e ((projected e off n).record (.live (count*e.bytes)))
    (projected e off n) (count*e.bytes)

theorem attach (e : Element) (count off n id backing : Nat)
    (small : count ≤ 4096) (many : n ≤ 4096)
    (aligned : off % e.bytes = 0) (room : off + n*e.bytes ≤ count*e.bytes) :
    Region e count off n id backing := by
  have base := Nat.le_trans (Nat.le_add_right _ _) room
  have low := Nat.le_trans base (Nat.mul_le_mul small (by cases e <;> decide : e.bytes ≤ 8))
  have fit : (projected e off n).view.Fits (count*e.bytes) := ⟨base,room⟩
  have fits : (view e count off n id backing).view.Fits (count*e.bytes) := ⟨base,room⟩
  have len : (view e count off n id backing).length = some n :=
    TypedArrays.live_length (i:=id) fits
  refine ⟨DataViews.index_natural (Nat.le_trans low (by decide)),(SmTypedAcross.bound e many).1,
    (SmTypedAcross.bound e small).2,?_,fit,len,?_,?_,TypedCtorBuffer.getters _ _ fit⟩
  · exact .aligned (start:=off) rfl aligned
      (.supplied (n:=n) rfl rfl (.success (size:=count*e.bytes) rfl (.explicit room)))
  · have inBounds : (view e count off n id backing).outOfBounds = false :=
      TypedArrays.live_iff.mpr fits
    rw [Witness.byteOffset,inBounds]
    rfl
  · rw [Witness.byteLength,len]
    rfl

end JsProof.Test262.SmTypedOffset

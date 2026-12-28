import ObjectResizableBuffer
import ObjectTypedArray

/-!
ECMA-262 (2025) §§23.2.5.1.3 and 25.1.6.6. After conversion of
byteOffset and length, construct a view on a live resizable buffer.
An omitted length makes an auto-length view. In particular no check
for a multiple of the element size applies to the remaining bytes.
A resize affects the capacity seen by every view of the same buffer.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Resizable
open Values

open TypedArrays

def sample (id : ObjectId) (v : View) (b : Block) : Witness :=
  ⟨id,v,.live b.size⟩

def create (id : ObjectId) (v : View) (b : Block) : Option Witness := do
  guard (decide (v.offset % v.element.bytes = 0))
  guard (!(sample id v b).outOfBounds)
  return sample id v b

structure Initialized (id : ObjectId) (v : View) (b : Block) (w : Witness) : Prop where
  aligned : v.offset % v.element.bytes = 0
  fits : v.Fits b.size
  exactView : w = sample id v b

theorem create_iff {i v b w} :
    create i v b = some w ↔ Initialized i v b w := by
  unfold create
  by_cases ok : v.offset % v.element.bytes = 0
  · rw [decide_eq_true ok]
    change (do guard (!(sample i v b).outOfBounds); pure (sample i v b)) = some w ↔ _
    cases check : (sample i v b).outOfBounds with
    | false =>
      exact ⟨fun h => ⟨ok,live_iff.mp check,(Option.some.inj h).symm⟩,
        fun ready => congrArg some ready.exactView.symm⟩
    | true =>
      constructor
      · intro bad;cases bad
      · intro ready
        have fits : (sample i v b).outOfBounds = false := live_iff.mpr ready.fits
        cases check.symm.trans fits
  · rw [decide_eq_false ok]
    constructor
    · intro bad;cases bad
    · intro bad;exact False.elim (ok bad.aligned)

theorem full (i j : ObjectId) (k : Element) (b : Block) :
    create i ⟨k,j,0,none⟩ b = some (sample i ⟨k,j,0,none⟩ b) ∧
    (sample i ⟨k,j,0,none⟩ b).length = some (b.size / k.bytes) :=
  ⟨create_iff.mpr ⟨Nat.zero_mod _,(tracking_iff rfl).mpr (Nat.zero_le _),rfl⟩,
    tracking_length rfl (Nat.zero_le _)⟩

variable {id : ObjectId} {v : View} {b t : Block} {n : Nat} {resources : Bool}

theorem touched (ok : Resize v.buffer b n resources (true,t)) :
    t.size = n ∧ (sample id v t).outOfBounds = decide (n < v.offset ∨ n < v.endOffset n) := by
  cases ok
  exact ⟨rfl,rfl⟩

theorem tracks (ok : Resize v.buffer b n resources (true,t))
    (auto : v.fixed = none) (inside : v.offset ≤ n) :
    (sample id v t).length = some ((n-v.offset)/v.element.bytes) := by
  cases ok
  exact tracking_length auto inside

theorem fixed (ok : Resize v.buffer b n resources (true,t)) {m : Nat}
    (count : v.fixed = some m) (fits : v.offset + m * v.element.bytes ≤ n) :
    (sample id v t).length = some m := by
  cases ok
  change (Witness.mk id v (.live n)).length = some m
  rw [live_length ((fixed_iff count).mpr fits),count]
  rfl

theorem invalid (ok : Resize v.buffer b n resources (true,t))
    (outside : ¬ v.Fits n) : (sample id v t).length = none := by
  cases ok
  have failed : (sample id v (resized v.buffer b n)).outOfBounds = true := by
    cases check : (sample id v (resized v.buffer b n)).outOfBounds with
    | true => rfl
    | false => exact False.elim (outside (live_iff.mp check))
  exact (out_of_bounds failed).1

theorem unchanged (ok : Resize v.buffer b n resources (false,t)) :
    sample id v t = sample id v b := by cases ok <;> rfl

end JsProof.Objects.Resizable

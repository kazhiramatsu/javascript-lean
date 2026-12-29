import Test262TypedRABBatchWrites
import Test262TypedCtorCopyBytes
import Test262TypedArrayWriteReadback

/-!
Untouched input bytes, arbitrary destination offset and separate
buffer identities. The writes are actual destination-width encodings.
The zero-offset specialization refines the constructor conversion loop.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABOrigin
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayResize (format)
open TypedArrays.Species (big)
open ForOf.Resize (scalar conversion)
open TypedCtorCopy (readAt)
open TypedArrays.Transfer (lane Copied)
open DataViews (Bytes Stores)

abbrev Cells := Nat → Nat

def Sampled (src : Witness) (le : Bool) (h : Bytes) (xs : Cells) (i n : Nat) :=
  ∀ j, i ≤ j → j < i+n →
    xs j < 21 ∧ readAt src le j h = .primitive (scalar src.view.element (xs j))

inductive Converted (src dst : Witness) (le : Bool) (shift : Nat) :
    Nat → Nat → Bytes → Bytes → Prop where
  | done : Converted src dst le shift i 0 h h
  | next : readAt src le i h = x →
      (format dst.view.element).encode x = some (word,nan) →
      Stores (lane dst.view le (shift+i)) word h k →
      Converted src dst le shift (i+1) n k t →
      Converted src dst le shift i (n+1) h t

structure Stored (dst : Witness) (le : Bool) (shift i n : Nat)
    (xs : Cells) (h t : Bytes) : Prop where
  elsewhere : ∀ id, id ≠ dst.view.buffer → ∀ p, t id p = h id p
  value : ∀ j, i ≤ j → j < i+n →
    readAt dst le (shift+j) t = .primitive (scalar dst.view.element (xs j))
  outside : ∀ k, k < shift+i ∨ shift+(i+n) ≤ k → readAt dst le k t = readAt dst le k h

variable {src dst : Witness} {le : Bool} {h k t : Bytes} {i j n shift : Nat} {xs : Cells}

theorem Converted.ctor (run : Converted src dst le 0 i n h t) :
    TypedCtorCopy.Converted src dst le i n h t := by
  induction run with
  | done => exact .done
  | next read enc store _ ih =>
    rw [Nat.zero_add] at store
    exact .step read enc store ih

theorem kind (e : Element) : (format e).big = big e := by cases e <;> rfl

theorem same_scalar {a d : Element} (same : big a = big d) (n : Nat) :
    scalar a n = scalar d n := by rw [scalar,scalar,kind,kind,same]

theorem encoded (e : Element) (lt : i < 21) :
    ByteConversions.Encoded (format e) (.primitive (scalar e i)) (scalar e i) := by
  have exact := IteratorResizeEdit.exact e lt
  rw [TypedRABBatch.exact_input e lt] at exact
  exact exact

theorem independent {word : Nat} (s : Stores (lane dst.view le i) word h k)
    (different : i ≠ j) : readAt dst le j k = readAt dst le j h := by
  apply congrArg (format dst.view.element).decode
  refine s.framed (b:=lane dst.view le j) ?_
  rcases Nat.lt_or_gt_of_ne different with before | after
  · exact .inr (.inl (TypedArrayWrite.disjoint ⟨dst,le,h⟩ before))
  · exact .inr (.inr (TypedArrayWrite.disjoint ⟨dst,le,h⟩ after))

theorem main_read {word : Nat} {nan : Bool} {x : V}
    (code : (format dst.view.element).encode x = some (word,nan))
    (value : (format dst.view.element).decode word = x)
    (written : Stores (lane dst.view le i) word h k) :
    readAt dst le i k = x := by
  have fits : word < 256^(lane dst.view le i).width := by
    change word < 256^dst.view.element.bytes
    rw [← (TypedArrayResize.codec _).1]
    exact (DataViews.Format.encoded code).1
  rw [readAt,written.recovered,Nat.mod_eq_of_lt fits,value]
end JsProof.Test262.TypedRABOrigin

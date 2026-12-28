import Test262IteratorStableWrites

/-!
All supported cell stores have exact encodings, including on Float16
and clamped arrays. After the store every disjoint byte span and all
corresponding scalar observations are preserved.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorResizeEdit
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorResizeCallback (emitted cells concrete atIndex)
open IteratorStable (Rule Write Mutation)
open KeyedTable.Read (take text word datum Reader Atom number)
open IteratorResize.Read (nat name width)
open Assign (lengthKey indexKey)
open IteratorResizeCallback (normalize)
open IteratorResizeCallback.Read (same compare items)
open IteratorRegrow (Views)
open IteratorResize (span)
open IteratorStable (setCell)
open ForOf.Resize (scalar conversion load)
open TypedArrays (SetRead)


def extra (e : Element) : Nat → Bool
  | 0 => true
  | n+1 => ByteConversions.compare (format e) (conversion e (10+n)) (scalar e (10+n)) &&
      extra e n

set_option maxHeartbeats 6000000 in
set_option exponentiation.threshold 4096 in
theorem twenty (e : Element) : extra e 11 = true := by
  cases e <;> kernel_rfl

theorem bound (e : Element) {n : Nat} (ok : extra e n = true) (lim : n ≤ 11) :
    ForOf.Resize.exactBelow e (10+n) = true := by
  induction n with
  | zero => exact ForOf.Resize.ten e
  | succ n ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    rw [Nat.add_succ,ForOf.Resize.exactBelow,
      Nat.mod_eq_of_lt (show 10+n < 128 from Nat.lt_of_le_of_lt
        (Nat.add_le_add_left (Nat.le_of_succ_le lim) 10) (by decide))]
    exact Bool.and_eq_true_iff.mpr ⟨head,ih tail (Nat.le_of_succ_le lim)⟩

theorem exact {n : Nat} (e : Element) (small : n < 21) :
    ByteConversions.Encoded (format e) (conversion e n) (scalar e n) := by
  have code := ForOf.Resize.exact_at (bound e (twenty e) (Nat.le_refl _)) small
  rw [Nat.mod_eq_of_lt (Nat.lt_trans small (show 21 < 128 by decide))] at code
  exact code

theorem written {e : Element} {le : Bool} {s : Buffer} {b : Block} {i v : Nat}
    (image : Image e le s b) (live : i < s.size) (small : v < 21) :
    ∃ bytes, SetRead (span e s.size) (format e) le i (conversion e v)
        (.primitive (scalar e v)) b.data bytes ∧
      Image e le (setCell s i v) (extent e s.size bytes) := by
  obtain ⟨word,nan,encoded,decoded⟩ := exact e small
  obtain ⟨bytes,write⟩ := (span e s.size).setRead le (TypedArrayResize.codec e).1
    live encoded decoded b.data
  refine ⟨bytes,write,image.bound,rfl,rfl,?_⟩
  intro k valid
  change load _ _ _ _ = .primitive (scalar _ (if k = i then v else s.cell k))
  by_cases same : k = i
  · subst k
    have read := write.observed
    rw [TypedArrays.Fixed.get,ite_eq_left (show i < (span e s.size).count from live)] at read
    rw [ite_eq_left rfl]
    exact read
  · obtain ⟨_,_,_,effect,_⟩ := write.effect
    have keep := effect.framed (ForOf.Typed.apart (span e s.size) le (Ne.symm same))
    rw [ite_eq_right same,← image.atIndex _ valid]
    exact congrArg (format e).decode keep
end JsProof.Test262.IteratorResizeEdit

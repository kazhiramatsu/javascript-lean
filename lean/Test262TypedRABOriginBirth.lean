import Test262TypedRABOriginImage
import Test262TypedCtorCopyRun

/-!
ECMA-262 (2025) §23.2.5.1.2. The destination of a typed-array
constructor is fresh even when the source is a resizable view.
Every source load after a destination write sees unchanged bytes.
Equal kinds clone the selected byte range including an offset.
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

open Resizable (Block)
open IteratorResize (Region Buffer Image Name)
open IteratorResizeEdit (Packet pack)
open ForOf.Resize (load observed number_of_scalar)

open TypedArrays.Construction (Geometry Initialized)
open TypedArrays.Copy (Path geometry target plan)
open IteratorResize (owner)

def fresh (id : ObjectId) (h : Bytes) : Bytes :=
  fun block pos => if block = id+1 then 0 else h block pos

variable {src dst : Witness} {le : Bool} {h k : Bytes} {e d : Element}
  {s : Buffer} {b : Block} {r : Region} {n : Nat} {ys : Packet} {xs : Cells}

theorem Sampled.preserves (seen : Sampled src le h xs 0 n)
    (stable : ∀ j, k src.view.buffer j = h src.view.buffer j) :
    Sampled src le k xs 0 n := by
  intro i lo hi
  obtain ⟨small,read⟩ := seen i lo hi
  refine ⟨small,Eq.trans ?_ read⟩
  apply congrArg (format src.view.element).decode
  apply DataViews.pack_congr
  exact fun _ _ => stable _

inductive Constructed (src : Witness) (d : Element) (n id : Nat)
    (le : Bool) (h k : Bytes) : Prop where
  | identical : Path src d (.cloned n) →
      Copied src (target d n id) 0 n n h k → Constructed src d n id le h k
  | different : Path src d (.converted n) →
      TypedCtorCopy.Converted src (target d n id) le 0 n h k → Constructed src d n id le h k

theorem constructed {id : ObjectId} (len : src.length = some n) (same : big src.view.element = big d)
    (route : Route src (target d n id) le 0 n n h k) : Constructed src d n id le h k := by
  cases route with
  | same clone => exact .identical (.cloned len clone.same) clone
  | cast other writes => exact .different (.converted len other same) writes.ctor

structure Returned (src : Witness) (d : Element) (n id : Nat) (le : Bool)
    (h : Bytes) (xs : Cells) (ys : Packet) : Prop where
  layout : Initialized d (.copy src) (geometry n)
  completion : TypedArrays.Copy.Route.reply d id (plan src d) = .normal (target d n id)
  distinct : src.id ≠ id ∧ src.view.buffer ≠ (target d n id).view.buffer
  allocated : ∀ i, fresh id h (target d n id).view.buffer i = 0
  length : TypedCtorCopy.LengthRead d n
  bytes : ∃ k, Constructed src d n id le (fresh id h) k ∧
    (∀ j, k src.view.buffer j = h src.view.buffer j) ∧
    Compared (target d n id) le k n xs ys

theorem returned (image : Image e le s b) (valid : r.length s.size = some n)
    (same : big e = big d) (small : below (column r s) n = true)
    (equal : values (column r s) n = ys) (id : ObjectId) (freshId : owner < id) :
    Returned (r.record e b) d n id le b.data (column r s) ys := by
  have size := (IteratorResize.measured image).trans valid
  have ready : Initialized d (.copy (r.record e b)) (geometry n) := .copied size same
  have result := TypedArrays.Copy.returned ready id
  have apart : (r.record e b).view.buffer ≠ (target d n id).view.buffer :=
    Nat.ne_of_lt (Nat.zero_lt_succ id)
  have stable : ∀ i, fresh id b.data (r.record e b).view.buffer i =
      b.data (r.record e b).view.buffer i := fun _ => ite_eq_right apart
  have input := (sampled image valid small).preserves stable
  obtain ⟨k,writes,done⟩ := transfer apart same size result.2 (Nat.le_of_eq (Nat.zero_add _)) input
  have bound := Nat.le_trans (Nat.le_add_left _ _) (IteratorResize.room valid)
  refine ⟨ready,result.1,⟨Nat.ne_of_lt freshId,apart⟩,fun _ => ite_eq_left rfl,
    TypedCtorCopy.measured _ _,k,constructed size same writes,
    fun j => (done.elsewhere _ apart j).trans (stable j),?_⟩
  refine compared result.2
    (Nat.le_trans bound (Nat.le_trans image.bound (by decide))) ?_ equal
  intro i lt
  have one := done.value i (Nat.zero_le _) (by rw [Nat.zero_add];exact lt)
  rw [Nat.zero_add] at one
  exact one
end JsProof.Test262.TypedRABOrigin

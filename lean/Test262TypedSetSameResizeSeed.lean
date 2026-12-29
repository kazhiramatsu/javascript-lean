import Test262TypedSetSameResizeColumn
import Test262TypedArrayWriteSet

/-!
The assignments use ordinary numeric index names in order.
Both typed views are created before the first write. The target's
initial bytes are therefore exactly those written through the source.
The execution proof uses actual [[Set]] and its primitive conversion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetSameResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness View)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot Filled exactCell)
open ByteConversions (Column atIndex)
open DataViews (Bytes zeros)
open TypedSetCopy (Pair Contents slots load)
open TypedArrays.Transfer (Runs Copied remote rawOps rawCopy)
open Resizable (Block Resize)
open ForOf.Resize (scalar)
open TypedArrayResize (format)
open TypedSpan (Indexed)
open TypedArrayWrite (fromView fromHeap setIndexed)
open TypedArrayIndex (region)
open Assign (indexKey)

def exact (e : Element) (x : Datum) :=
  decide (TypedArrayWrite.scalar (TypedArrayWrite.isBig e) x = some (.normal x)) && exactCell e x

def OwnWrite (w : Witness) (le : Bool) (i : Nat) (x : Datum) (before after : Bytes) :=
  let a := Snapshot.mk w le before
  let t := Snapshot.mk w le after
  ∀ (S : Type) (hook : TypedArrayWrite.Primitive S) (call : Calls S) (h : Heap S),
    setIndexed hook call (fromView a) (fromHeap a h) (indexKey i) (.primitive x) (.object w.id) =
      some (.normal true,fromHeap t h)

inductive Assignments (w : Witness) (le : Bool) : Nat → Column → Bytes → Bytes → Prop where
  | nil : Assignments w le i [] h h
  | cons : OwnWrite w le i x h t → Assignments w le (i+1) xs t last →
      Assignments w le i (x::xs) h last

variable {e : Element} {xs : Column} {w : Witness} {n i : Nat} {le : Bool}

theorem writes (exactly : xs.all (exact w.view.element) = true) (full : w.length = some n)
    (small : n ≤ 10) (room : i+xs.length ≤ n) (le : Bool) (h : Bytes) :
    ∃ k, Filled w le i xs h k ∧ Assignments w le i xs h k := by
  induction xs generalizing i h with
  | nil => exact ⟨h,.nil,.nil⟩
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true,exact,Bool.and_eq_true,decide_eq_true_eq] at exactly
    obtain ⟨⟨scalar,ok⟩,rest⟩ := exactly
    obtain ⟨word,nan,encode,decode⟩ := ByteConversions.compare_iff.mp ok
    have inside : i < n := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos _)) room
    let code := TypedSearch.key_proof (Nat.lt_of_lt_of_le inside small)
    let t := (region w le i).write word h
    have step : OwnWrite w le i x h t := by
      intro S hook call mem
      apply TypedArrayWrite.indexed_iff.mpr
      exact ⟨_,code.canonical,.same rfl
        (.done (.scalar rfl scalar) (.hit (code.valid _ _ full inside) encode))⟩
    have next : i+1+xs.length ≤ n := by
      rw [Nat.add_assoc,Nat.add_comm 1]
      exact room
    obtain ⟨k,fill,assigned⟩ := ih rest next t
    exact ⟨k,.cons encode decode ((region w le i).stores word h) fill,.cons step assigned⟩

def block (e : Element) (n m : Nat) (h : Bytes) : Block := ⟨n*e.bytes,m*e.bytes,h⟩

structure Seed (e : Element) (le : Bool) (m : Nat) (xs : Column) (h : Bytes) : Prop where
  written : Assignments (record 1 e (block e xs.length m zeros)) le 0 xs zeros h
  image : Image e le m (block e xs.length m h) xs

theorem seed (ok : xs.all (exact e) = true) (small : xs.length ≤ 10) (m : Nat) (le : Bool) :
    ∃ h, Seed e le m xs h := by
  let w := record 1 e (block e xs.length m zeros)
  have count : w.length = some xs.length := by
    unfold w
    rw [record,TypedArrays.tracking_length rfl (Nat.zero_le _)]
    change some ((xs.length*e.bytes-0)/e.bytes) = _
    rw [Nat.sub_zero,Nat.mul_div_cancel _ e.positive]
  obtain ⟨h,fill,steps⟩ := writes (w:=w) (i:=0) ok count small
    (by rw [Nat.zero_add];exact Nat.le_refl _) le zeros
  refine ⟨h,steps,rfl,rfl,?_⟩
  intro j x hit
  have seen := fill.read hit
  rw [Nat.zero_add] at seen
  unfold Snapshot.value Snapshot.span DataViews.Span.read at seen
  dsimp only [w,record,view] at seen
  rw [Nat.zero_add] at seen
  exact seen
end JsProof.Test262.TypedSetSameResize

import Test262TypedSetTablesRun
import Test262TypedRABOriginImage

/-!
Projecting one list of naturals into a concrete column is safe
only for exact, same-family values. Prove that this projection
commutes with overlay. No equality of encodings across kinds.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABSetSource
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Species (big)
open TypedArrayResize (format)
open TypedArrayIndex (Snapshot exactCell Filled)
open TypedSetCopy (Contents)
open TypedCtorCopy (readAt)
open DataViews (Bytes zeros)
open ForOf.Resize (scalar conversion)
open ByteConversions (Column atIndex)
open IteratorResizeEdit (cell pack unpackCells)
open IteratorResize (Buffer Region Image Name owner extent)
open IteratorRegrow (Views)
open IteratorStable (Setup)
open Resizable (Block)
open TypedRABOrigin (Cells Sampled Compared values column below)
abbrev Row := List Nat

def entries (d : Element) (xs : Row) : Column := xs.map (scalar d)

def replaceAt (ys : Row) (k : Nat) : Nat → Row → Row
  | _,[] => []
  | j,x::xs =>
    (if j < k then x else if j-k < ys.length then cell ys (j-k) else x) ::
      replaceAt ys k (j+1) xs

def replace (xs ys : Row) (k : Nat) := replaceAt ys k 0 xs

variable {a : Witness} {h : Bytes} {d : Element} {le : Bool} {xs ys : Row} {i n : Nat}

theorem width (d : Element) (xs : Row) : (entries d xs).length = xs.length :=
  List.length_map _

theorem entry (d : Element) (xs : Row) (i : Nat) :
    atIndex (entries d xs) i =
      if i < xs.length then some (scalar d (cell xs i)) else none := by
  induction xs generalizing i with
  | nil => rw [List.length_nil,ite_eq_right (Nat.not_lt_zero i)];rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      change atIndex (entries d xs) i = _
      rw [ih,List.length_cons]
      by_cases live : i < xs.length
      · rw [ite_eq_left live,ite_eq_left (Nat.succ_lt_succ live)];rfl
      rw [ite_eq_right live,ite_eq_right (fun h => live (Nat.lt_of_succ_lt_succ h))]

theorem replace_commutes (d : Element) (k : Nat) (ys : Row) (j : Nat) (xs : Row) :
    entries d (replaceAt ys k j xs) =
      TypedSetCopy.applyAt (entries d ys) k j (entries d xs) := by
  induction xs generalizing j with
  | nil => rfl
  | cons x xs ih =>
    rw [replaceAt]
    change scalar d _ :: entries d (replaceAt ys k (j+1) xs) =
      TypedSetCopy.applyAt _ _ _ (scalar d x :: entries d xs)
    rw [ih,TypedSetCopy.applyAt,TypedSetCopy.select,entry]
    by_cases low : j < k
    · rw [ite_eq_left low,ite_eq_left low]
    rw [ite_eq_right low,ite_eq_right low]
    by_cases live : j-k < ys.length
    · rw [ite_eq_left live,ite_eq_left live];rfl
    rw [ite_eq_right live,ite_eq_right live];rfl

theorem overlay (d : Element) (xs ys : Row) (k : Nat) :
    entries d (replace xs ys k) = TypedSetCopy.overlay (entries d xs) (entries d ys) k :=
  replace_commutes d k ys 0 xs

theorem replace_length (xs ys : Row) (k : Nat) : (replace xs ys k).length = xs.length := by
  rw [← width .int8,overlay,TypedSetCopy.overlay,TypedSetCopy.applyAt_length,width]

theorem exact_entry (d : Element) (small : i < 21) :
    exactCell d (scalar d i) = true := by
  have agree : TypedArrayIndex.converted d (scalar d i) = conversion d i := by cases d <;> rfl
  rw [exactCell,agree]
  exact ByteConversions.compare_iff.mpr (IteratorResizeEdit.exact d small)

theorem exact_row (d : Element) (ok : ∀ i, i < ys.length → cell ys i < 21) :
    (entries d ys).all (exactCell d) = true := by
  induction ys with
  | nil => rfl
  | cons x ys ih =>
    change (exactCell d (scalar d x) && (entries d ys).all (exactCell d)) = true
    exact Bool.and_eq_true_iff.mpr ⟨exact_entry d (ok 0 (Nat.succ_pos _)),
      ih (fun i lt => ok (i+1) (Nat.succ_lt_succ lt))⟩

theorem contents (read : ∀ i, i < xs.length →
    readAt a le i h = .primitive (scalar d (cell xs i))) :
    Contents a le h (entries d xs) := by
  intro i x hit
  rw [entry] at hit
  split at hit
  · next live => cases hit;exact read i live
  · cases hit

theorem read_row (ok : Contents a le h (entries d xs)) (live : i < xs.length) :
    readAt a le i h = .primitive (scalar d (cell xs i)) :=
  ok i _ (by rw [entry,ite_eq_left live])

theorem packet_length (xs : Cells) (n : Nat) : (values xs n).length = n :=
  IteratorResizeEdit.width ⟨n,xs⟩ 0 n

theorem packet_cell (xs : Cells) (live : i < n) : cell (values xs n) i = xs i := by
  have got := IteratorResizeEdit.shifted ⟨n,xs⟩ 0 live
  rw [Nat.zero_add] at got
  exact got

theorem rebuild (xs : Row) (len : xs.length = n) : values (cell xs) n = xs := by
  subst n
  suffices ∀ (s : Buffer) (i : Nat), (∀ j, s.cell (i+j) = cell xs j) →
      IteratorResizeEdit.exportCells s i xs.length = xs by
    exact this (unpackCells xs) 0 (by intro j;rw [Nat.zero_add];rfl)
  induction xs with
  | nil => intros;rfl
  | cons x xs ih =>
    intro s i h
    rw [List.length_cons,IteratorResizeEdit.exportCells,show s.cell i = x from h 0,
      ih s (i+1) (fun j => by rw [Nat.add_assoc,Nat.add_comm 1];exact h (j+1))]
end JsProof.Test262.TypedRABSetSource

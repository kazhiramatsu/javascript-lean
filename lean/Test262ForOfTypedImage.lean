import Test262ForOfTypedBytes

/-!
Pointwise memory simulation. Constructor initialization writes
in source order. A later write preserves all prior distinct elements.
The logical list thereafter mirrors the live fixed view on every
in-bounds index, with no assumptions on the initial byte contents.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Typed
open JsProof.Objects.DataViews (Bytes)
open JsProof.Objects.TypedArrays (Fixed SetRead)
open ByteConversions (Field)
open TypedArrayConversion (element signature)
open TypedArrayInstances (initial)

def cell : List Nat → Nat → Option Nat
  | [],_ => none
  | x :: _,0 => some x
  | _ :: xs,i+1 => cell xs i

def change (value : Nat) : List Nat → Nat → List Nat
  | [],_ => []
  | _ :: xs,0 => value :: xs
  | x :: xs,i+1 => x :: change value xs i

theorem change_length (x : Nat) (xs : List Nat) (i : Nat) :
    (change x xs i).length = xs.length := by
  induction xs generalizing i with
  | nil => rfl
  | cons v xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact congrArg Nat.succ (ih i)

theorem cell_length {xs : List Nat} {i v} (atIndex : cell xs i = some v) :
    i < xs.length := by
  induction xs generalizing i with
  | nil => cases atIndex
  | cons v xs ih =>
    cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ i => exact Nat.succ_lt_succ (ih atIndex)

theorem no_cell {xs : List Nat} {i} (absent : cell xs i = none) :
    xs.length ≤ i := by
  induction xs generalizing i with
  | nil => exact Nat.zero_le _
  | cons v xs ih =>
    cases i with
    | zero => cases absent
    | succ i => exact Nat.succ_le_succ (ih absent)

theorem read_change (xs : List Nat) {i} (valid : i < xs.length) (x : Nat) :
    cell (change x xs i) i = some x := by
  induction xs generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero _ valid)
  | cons v xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (Nat.lt_of_succ_lt_succ valid)

theorem read_distinct (x : Nat) (xs : List Nat) {i j} (other : i ≠ j) :
    cell (change x xs i) j = cell xs j := by
  induction xs generalizing i j with
  | nil => rfl
  | cons v xs ih =>
    cases i <;> cases j <;> first | rfl | exact False.elim (other rfl) | exact ih (fun eq => other (congrArg Nat.succ eq))

inductive Initialization (a : Fixed) (f : Field) (little : Bool) :
    Nat → List Nat → Bytes → Bytes → Prop
  | empty : Initialization a f little start [] h h
  | more : Writes a f little start x h t →
      Initialization a f little (start+1) xs t k →
      Initialization a f little start (x :: xs) h k

structure Mirrors (a : Fixed) (f : Field) (little : Bool) (xs : List Nat) (h : Bytes) : Prop where
  kind : a.kind = element f
  size : xs.length = a.count
  read : ∀ i x, cell xs i = some x → a.get f.format little i h = .primitive (datum x)

variable {a : Fixed} {f : Field} {little : Bool} {start : Nat} {xs : List Nat}
  {h k : Bytes}

theorem allocate_bytes (kind : a.kind = element f)
    (room : start + xs.length ≤ a.count) (all : xs.all (supported f) = true)
    (little : Bool) (h : Bytes) :
    ∃ k, Initialization a f little start xs h k := by
  induction xs generalizing start h with
  | nil => exact ⟨h,.empty⟩
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at all
    rw [List.length,Nat.add_comm xs.length 1,← Nat.add_assoc] at room
    have ok : start < a.count := Nat.le_trans (Nat.le_add_right _ _) room
    obtain ⟨t,write⟩ := write_exists kind all.1 ok little h
    obtain ⟨k,rest⟩ := ih room all.2 t
    exact ⟨k,.more write rest⟩

theorem Initialization.earlier (writes : Initialization a f little start xs h k)
    {j} (before : j < start) :
    a.get f.format little j k = a.get f.format little j h := by
  induction writes with
  | empty => rfl
  | more write _ ih =>
    exact (ih (Nat.lt_succ_of_lt before)).trans (write.distinct (Nat.ne_of_gt before))

theorem Initialization.each (writes : Initialization a f little start xs h k)
    {i x} (atIndex : cell xs i = some x) :
    a.get f.format little (start+i) k = .primitive (datum x) := by
  induction writes generalizing i x with
  | empty => cases atIndex
  | @more start x h t xs k write rest ih =>
    cases i with
    | zero =>
      cases atIndex
      exact (rest.earlier (Nat.lt_succ_self _)).trans write.observed
    | succ i =>
      rw [Nat.add_comm i 1,← Nat.add_assoc]
      exact ih atIndex

theorem initialized (writes : Initialization a f little 0 xs h k)
    (kind : a.kind = element f) (size : xs.length = a.count) :
    Mirrors a f little xs k := by
  refine ⟨kind,size,?_⟩
  intro i x eq
  have seen := writes.each eq
  rw [Nat.zero_add] at seen
  exact seen

theorem Mirrors.changed (before : Mirrors a f little xs h) {i x}
    (write : Writes a f little i x h k) :
    Mirrors a f little (change x xs i) k := by
  refine ⟨before.kind,(change_length _ _ _).trans before.size,?_⟩
  intro j value stored
  by_cases eq : i = j
  · subst j
    have inside := write.index
    rw [← before.size] at inside
    rw [read_change _ inside] at stored
    cases stored
    exact write.observed
  · rw [read_distinct _ _ eq] at stored
    exact (write.distinct eq).trans (before.read _ _ stored)

end JsProof.Test262.ForOf.Typed

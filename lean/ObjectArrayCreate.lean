import ObjectArrayIndex

/-! ECMA-262 (2025) §§10.4.2, 13.2.4 and 23.1.1.1. Array literals
retain elisions. Constructor arguments have already been evaluated,
and the prototype was obtained before invoking this operation. The only
failure here is an invalid length. The caller creates its RangeError. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Arrays
open Assign Values

abbrev Slots := List (Option Value)

def cells : Nat → Slots → List (Key × Descriptor)
  | _, [] => []
  | n, none :: tail => cells (n+1) tail
  | n, some v :: tail => (indexKey n,.fresh v) :: cells (n+1) tail

def build (proto : Option ObjectId) (n : Nat) (xs : Slots) : Object :=
  {prototype := proto, properties := (lengthKey,lengthDesc n true) :: cells 0 xs}

def literal (proto : Option ObjectId) (xs : Slots) : Option Object :=
  if xs.length ≤ maxLength then some (build proto xs.length xs) else none

def construct (proto : Option ObjectId) : List Value → Option Object
  | [.primitive (.number x)] => (asLength x).map (fun n => build proto n [])
  | values => literal proto (values.map some)

def numeric (values : List Value) : Prop :=
  ∃ x, values = [.primitive (.number x)]

inductive Constructs (proto : Option ObjectId) : List Value → Option Object → Prop where
  | length : asLength x = some n →
      Constructs proto [.primitive (.number x)] (some (build proto n []))
  | invalid : asLength x = none → Constructs proto [.primitive (.number x)] none
  | items : ¬ numeric vs → vs.length ≤ maxLength →
      Constructs proto vs (some (build proto vs.length (vs.map some)))
  | overflow : ¬ numeric vs → maxLength < vs.length → Constructs proto vs none

variable {proto : Option ObjectId} {values : List Value} {out : Option Object}
  {xs : Slots} {n i : Nat} {o : Object} {v : Value}

theorem construct_items (other : ¬ numeric values) (proto : Option ObjectId) :
    construct proto values = literal proto (values.map some) := by
  rw [construct]
  exact fun x eq => other ⟨x,eq⟩

theorem Constructs.run (ok : Constructs proto values out) : construct proto values = out := by
  cases ok with
  | length good => rw [construct,good]; rfl
  | invalid bad => rw [construct,bad]; rfl
  | items other small =>
    rw [construct_items other,literal,List.length_map,ite_eq_left small]
  | overflow other large =>
    rw [construct_items other,literal,List.length_map,ite_eq_right (Nat.not_le_of_lt large)]

theorem construct_iff : construct proto values = out ↔ Constructs proto values out := by
  refine ⟨?_,Constructs.run⟩
  intro eq
  subst out
  have mode : numeric values ∨ ¬ numeric values := by
    cases values with
    | nil => exact Or.inr (by rintro ⟨_,eq⟩; cases eq)
    | cons a rest =>
      cases rest with
      | cons => exact Or.inr (by rintro ⟨_,eq⟩; cases eq)
      | nil =>
        cases a with
        | primitive p =>
          cases p with
          | number x => exact Or.inl ⟨x,rfl⟩
          | _ => exact Or.inr (by rintro ⟨_,eq⟩; cases eq)
        | _ => exact Or.inr (by rintro ⟨_,eq⟩; cases eq)
  rcases mode with ⟨x,rfl⟩ | non
  · rw [construct]
    cases chosen : asLength x with
    | none => exact .invalid chosen
    | some n => exact .length chosen
  · rw [construct_items non,literal,List.length_map]
    split
    · next small => exact .items non small
    · next large => exact .overflow non (Nat.lt_of_not_ge large)

theorem Constructs.deterministic {other : Option Object}
    (first : Constructs proto values out) (second : Constructs proto values other) :
    out = other := first.run.symm.trans second.run

theorem construct_boxed (proto : Option ObjectId) (id : ObjectId) :
    construct proto [.object id] = some (build proto 1 [some (.object id)]) := rfl

theorem construct_empty (proto : Option ObjectId) :
    construct proto [] = some (build proto 0 []) := rfl

theorem build_length (proto : Option ObjectId) (xs : Slots) (small : n ≤ maxLength) :
    lengthOf (build proto n xs) = some (n,true) := by
  have hit : (build proto n xs).own lengthKey = some (lengthDesc n true) := rfl
  rw [lengthOf,hit,lengthDesc]
  dsimp only
  rw [asLength_natural small]
  rfl

theorem literal_length (ok : literal proto xs = some o) :
    lengthOf o = some (xs.length,true) ∧ o.prototype = proto := by
  rw [literal] at ok
  split at ok
  · next small => cases ok; exact ⟨build_length _ _ small,rfl⟩
  · cases ok

theorem construct_length (ok : construct proto values = some o) :
    o.prototype = proto ∧
      ((¬ numeric values ∧ lengthOf o = some (values.length,true)) ∨
       ∃ x m, values = [.primitive (.number x)] ∧ asLength x = some m ∧
         lengthOf o = some (m,true) ∧ ∀ k, k ≠ lengthKey → o.own k = none) := by
  cases construct_iff.mp ok with
  | items other small => exact ⟨rfl,.inl ⟨other,build_length _ _ small⟩⟩
  | length good =>
    refine ⟨rfl,.inr ⟨_,_,rfl,good,build_length _ _ ((asLength_iff _ _).mp good).1,?_⟩⟩
    intro k other
    change (if k = lengthKey then some _ else none) = none
    exact ite_eq_right other

private def cellRead (n : Nat) (xs : Slots) (k : Key) : Option Descriptor :=
  ({properties := cells n xs} : Object).own k

private theorem read_cons (n : Nat) (xs : Slots) (k : Key) (v : Value) :
    cellRead n (some v :: xs) k =
      if k = indexKey n then some (.fresh v) else cellRead (n+1) xs k := rfl

private theorem cell_before (small : n + xs.length ≤ maxLength) (lower : i < n) :
    cellRead n xs (indexKey i) = none := by
  induction xs generalizing n with
  | nil => rfl
  | cons v vs ih =>
    rw [List.length_cons,Nat.add_succ,← Nat.succ_add] at small
    have below := Nat.le_trans (Nat.le_add_right _ _) small
    have tail := ih small (Nat.lt_succ_of_lt lower)
    cases v with
    | none => exact tail
    | some v =>
      have ne : indexKey i ≠ indexKey n :=
        fun eq => Nat.ne_of_lt lower (indexKey_injective (Nat.lt_trans lower below) below eq)
      rw [read_cons,ite_eq_right ne]
      exact tail

def slot : Slots → Nat → Option Value
  | [], _ => none
  | v :: _, 0 => v
  | _ :: tail, j+1 => slot tail j

private theorem cell_at (small : n + xs.length ≤ maxLength) (idx : n+i < maxLength) :
    cellRead n xs (indexKey (n+i)) = (slot xs i).map Descriptor.fresh := by
  induction xs generalizing n i with
  | nil => rfl
  | cons v vs ih =>
    rw [List.length_cons,Nat.add_succ,← Nat.succ_add] at small
    have below := Nat.le_trans (Nat.le_add_right _ _) small
    cases i with
    | zero =>
      cases v with
      | none => exact cell_before (n := n+1) (xs := vs) small (Nat.lt_succ_self n)
      | some v => rw [read_cons,Nat.add_zero,ite_eq_left rfl]; rfl
    | succ j =>
      rw [Nat.add_succ,← Nat.succ_add] at idx ⊢
      have tail := ih small idx
      cases v with
      | none => exact tail
      | some v =>
        have large : n < n.succ+j := Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_add_right _ _)
        have ne : indexKey (n.succ+j) ≠ indexKey n :=
          fun eq => Nat.ne_of_gt large (indexKey_injective idx below eq)
        rw [read_cons,ite_eq_right ne]
        exact tail

theorem build_slot (proto : Option ObjectId) (n : Nat) (small : xs.length ≤ maxLength)
    (idx : i < maxLength) :
    (build proto n xs).own (indexKey i) = (slot xs i).map Descriptor.fresh := by
  change (if indexKey i = lengthKey then some (lengthDesc n true)
    else cellRead 0 xs (indexKey i)) = _
  rw [ite_eq_right (indexKey_not_length idx)]
  have own := cell_at (xs := xs) (n := 0) (i := i)
    (by rw [Nat.zero_add]; exact small) (by rw [Nat.zero_add]; exact idx)
  rw [Nat.zero_add] at own
  exact own

theorem literal_slot (ok : literal proto xs = some o) (i : Nat) (idx : i < maxLength) :
    o.own (indexKey i) = (slot xs i).map Descriptor.fresh := by
  rw [literal] at ok
  split at ok
  · next small => cases ok; exact build_slot _ _ small idx
  · cases ok

theorem construct_slot (ok : construct proto values = some o) (other : ¬ numeric values)
    (i : Nat) (idx : i < maxLength) :
    o.own (indexKey i) = (slot (values.map some) i).map Descriptor.fresh := by
  rw [construct_items other] at ok
  exact literal_slot ok i idx

end JsProof.Objects.Arrays

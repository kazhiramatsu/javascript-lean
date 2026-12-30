import ObjectArrayCreate
import Test262StringCasePlaneBounds

/-! The mapping is a dense Array of dense pairs. Allocate each pair at a
fresh object identity following the parent Array. The prototype is the
Array prototype of the existing string realm. All observed descriptors
are own data properties, so reads do not invoke accessors. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.StringCasePlane
open Objects
open Values (Text Number)
open Strings.Casing (Direction)

open Arrays (Slots maxLength build)
open Assign (lengthKey indexKey)
open StringScripts (World getter)

structure Pair where
  upper : Text
  lower : Text

def entry (i : Nat) : Pair := ⟨output .upper i,output .lower i⟩

def rows (n : Nat) := (List.range' 0 n).map entry

def base : ObjectId := StringCodes.initial.nodes.length

def pairId (i : Nat) : ObjectId := (base + 1) + i

def slots (p : Pair) : Slots :=
  [some (.primitive (.text p.upper)),some (.primitive (.text p.lower))]

def pair (p : Pair) : Object := build (some 1) 2 (slots p)

def items (n : Nat) : Slots :=
  (List.range' 0 n).map (fun i => some (.object (pairId i)))

def table (n : Nat) : Object := build (some 1) n (items n)

def realm (ps : List Pair) : World :=
  { StringCodes.initial with
    nodes := StringCodes.initial.nodes ++ (table ps.length :: ps.map pair) }

theorem total (n : Nat) : (rows n).length = n := by
  rw [rows,List.length_map,List.length_range']

theorem installed (ps : List Pair) :
    StringCodes.Selected (realm ps) .units (realm ps) := StringCodes.selected rfl

def atIndex {α : Type} : List α → Nat → Option α
  | [],_ => none
  | x :: _,0 => some x
  | _ :: rest,i+1 => atIndex rest i

theorem after {α : Type} (xs ys : List α) (i : Nat) :
    atIndex (xs ++ ys) (xs.length + i) = atIndex ys i := by
  induction xs with
  | nil => rw [List.length_nil,Nat.zero_add,List.nil_append]
  | cons x xs ih => rw [List.length_cons,Nat.succ_add,List.cons_append,atIndex,ih]

theorem mapped {α β : Type} (xs : List α) (f : α → β) (i : Nat) :
    atIndex (xs.map f) i = (atIndex xs i).map f := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => cases i with
    | zero => rfl
    | succ i => exact ih i

theorem number {i n : Nat} (lt : i < n) (start : Nat) :
    atIndex (List.range' start n) i = some (start + i) := by
  induction n generalizing i start with
  | zero => exact False.elim (Nat.not_lt_zero _ lt)
  | succ n ih =>
    rw [List.range'_succ]
    cases i with
    | zero => rfl
    | succ i =>
      rw [atIndex,ih (Nat.lt_of_succ_lt_succ lt),Nat.add_right_comm]
      rfl

theorem address {S : Type} (h : Heap S) (i : Nat) : h.node i = atIndex h.nodes i := by
  cases h with
  | mk nodes extra =>
    induction nodes generalizing i with
    | nil => cases i <;> rfl
    | cons x xs ih =>
      cases i with
      | zero => rfl
      | succ i => exact ih i

theorem parent (ps : List Pair) : (realm ps).node base = some (table ps.length) := by
  rw [address]
  exact after StringCodes.initial.nodes _ 0

theorem item {i n : Nat} (h : i < n) : atIndex (rows n) i = some (entry i) := by
  rw [rows,mapped,number h,Nat.zero_add]
  rfl

theorem child {ps : List Pair} {i : Nat} {p : Pair} (h : atIndex ps i = some p) :
    (realm ps).node (pairId i) = some (pair p) := by
  rw [address,pairId,Nat.add_assoc]
  change atIndex (StringCodes.initial.nodes ++ _) (base + _) = _
  rw [base,after,Nat.one_add,atIndex,mapped,h]
  rfl

theorem built {n : Nat} (h : n ≤ maxLength) : Arrays.literal (some 1) (items n) = some (table n) := by
  have size : (items n).length = n := by rw [items,List.length_map,List.length_range']
  rw [Arrays.literal,size,ite_eq_left h]
  rfl

theorem occupied {i n : Nat} (h : i < n) :
    Arrays.slot (items n) i = some (.object (pairId i)) := by
  have exactAt (xs : Slots) (k : Nat) : Arrays.slot xs k = (atIndex xs k).join := by
    induction xs generalizing k with
    | nil => cases k <;> rfl
    | cons x xs ih => cases k with
      | zero => rfl
      | succ k => exact ih k
  rw [exactAt,items,mapped,number h,Nat.zero_add]
  rfl

def Reads (ps : List Pair) (owner : ObjectId) (k : Key) (v : Objects.Value) : Prop :=
  Get getter (realm ps) owner k (.object owner) 1 (.normal v,realm ps)

theorem data {ps : List Pair} {id : ObjectId} {o : Object} {k : Key} {v : Objects.Value}
    {w e c : Bool} (owner : (realm ps).node id = some o)
    (own : o.own k = some (.data v w e c)) : Reads ps id k v := by
  unfold Reads
  apply Objects.get_iff.mpr
  rw [Objects.get,Objects.search,owner]
  dsimp only
  rw [own]
  rfl

theorem extent (ps : List Pair) :
    Reads ps base lengthKey (.primitive (.number (.ofNat ps.length))) :=
  data (w:=true) (e:=false) (c:=false) (parent ps) rfl

theorem table_get {ps : List Pair} {i : Nat} (fits : ps.length ≤ maxLength)
    (ok : i < ps.length) : Reads ps base (indexKey i) (.object (pairId i)) := by
  have found := Arrays.literal_slot (built fits) i (Nat.lt_of_lt_of_le ok fits)
  rw [occupied ok] at found
  exact data (w:=true) (e:=true) (c:=true) (parent ps) found

theorem pair_get {ps : List Pair} {i : Nat} {p : Pair} (hit : atIndex ps i = some p) :
    Reads ps (pairId i) (indexKey 0) (.primitive (.text p.upper)) ∧
    Reads ps (pairId i) (indexKey 1) (.primitive (.text p.lower)) := by
  have owned := child hit
  exact ⟨data (w:=true) (e:=true) (c:=true) owned rfl,
    data (w:=true) (e:=true) (c:=true) owned rfl⟩

end JsProof.Test262.StringCasePlane

import ObjectEnumerateRows
import ObjectArrayBlock
import ObjectArrayIndex

/-!
A sequence of distinct, increasing array indices creates the same
enumeration order for all choices of values. Index spelling is the
canonical decimal string, including for the string passed to a callback.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Objects.Enumerate.Indexed
open Assign (indexKey)
open Arrays (maxLength index_rank indexKey_parses)

def increasing (id : α → Nat) : Nat → List α → Bool
  | _,[] => true
  | lo,x::xs => decide (lo ≤ id x ∧ id x < maxLength) && increasing id (id x+1) xs

def decimal (n : Nat) := (Nat.toDigits 10 n).map Char.toNat

def entries (id : α → Nat) (value : α → Value) (xs : List α) : Fields :=
  xs.map (fun x => (decimal (id x),value x))

def table (proto : Option ObjectId) (id : α → Nat) (value : α → Value) (xs : List α) : Object :=
  {prototype:=proto,properties:=xs.map (fun x => (indexKey (id x),Descriptor.fresh (value x)))}

variable {id : α → Nat} {lo : Nat} {xs : List α} {x : α}

theorem fromMap {f : α → β} {v : β} (mem : v ∈ xs.map f) :
    ∃ a ∈ xs, f a = v := by
  induction xs with
  | nil => contradiction
  | cons a rest ih =>
    rcases List.mem_cons.mp mem with eq | tail
    · exact ⟨a,.head _,eq.symm⟩
    obtain ⟨b,hb,eq⟩ := ih tail
    exact ⟨b,.tail _ hb,eq⟩

theorem within (ok : increasing id lo xs = true) (mem : x ∈ xs) :
    lo ≤ id x ∧ id x < maxLength := by
  induction xs generalizing lo with
  | nil => contradiction
  | cons a rest ih =>
    rw [increasing,Bool.and_eq_true,decide_eq_true_eq] at ok
    rcases List.mem_cons.mp mem with rfl | later
    · exact ok.1
    obtain ⟨next,small⟩ := ih ok.2 later
    exact ⟨Nat.le_trans ok.1.1 (Nat.le_trans (Nat.le_succ _) next),small⟩

theorem ranks (ok : increasing id lo xs = true) :
    (xs.map (fun x => indexKey (id x))).Pairwise (fun a b => a.rank ≤ b.rank) := by
  induction xs generalizing lo with
  | nil => exact .nil
  | cons a rest ih =>
    rw [increasing,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [List.map_cons,List.pairwise_cons]
    refine ⟨?_,ih ok.2⟩
    intro k mem
    obtain ⟨b,hb,rfl⟩ := fromMap mem
    obtain ⟨lt,small⟩ := within ok.2 hb
    rw [index_rank (indexKey_parses ok.1.2),index_rank (indexKey_parses small)]
    exact Nat.le_trans (Nat.le_succ _) lt

theorem own (proto : Option ObjectId) (value : α → Value)
    (ok : increasing id lo xs = true) (mem : x ∈ xs) :
    (table proto id value xs).own (indexKey (id x)) = some (.fresh (value x)) := by
  induction xs generalizing lo with
  | nil => contradiction
  | cons a rest ih =>
    rw [increasing,Bool.and_eq_true,decide_eq_true_eq] at ok
    change (if indexKey (id x) = indexKey (id a) then some (.fresh (value a))
      else (table proto id value rest).own (indexKey (id x))) = _
    rcases List.mem_cons.mp mem with rfl | later
    · exact ite_eq_left rfl
    obtain ⟨lt,small⟩ := within ok.2 later
    have ne : indexKey (id x) ≠ indexKey (id a) := fun eq =>
      Nat.ne_of_lt lt (Arrays.indexKey_injective ok.1.2 small eq.symm)
    rw [ite_eq_right ne]
    exact ih ok.2 later

theorem keys (proto : Option ObjectId) (value : α → Value) (ok : increasing id lo xs = true) :
    (table proto id value xs).ownKeys = namesOf (entries id value xs) := by
  have eq : (table proto id value xs).creationOrder = xs.map (fun x => indexKey (id x)) := by
    rw [Object.creationOrder,table,List.map_map]
    rfl
  rw [Object.ownKeys_of_ordered _ (eq.symm ▸ ranks ok),eq,namesOf,entries,List.map_map]
  rfl

theorem visible (proto : Option ObjectId) (value : α → Value) (ok : increasing id lo xs = true) :
    Visible (table proto id value xs) (entries id value xs) := by
  intro cell member
  obtain ⟨a,mem,rfl⟩ := fromMap member
  exact own proto value ok mem

end JsProof.Objects.Enumerate.Indexed

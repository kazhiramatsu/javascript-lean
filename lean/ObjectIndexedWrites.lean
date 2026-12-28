import ObjectIteratorIndexedData
import ObjectArrayIndex
import ObjectEffects

/-!
Ordinary objects, including ordinary function objects, can receive
integer-keyed data properties without changing their length. Accessor
dispatch and array exotic [[DefineOwnProperty]] are distinct paths.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.OrdinaryIndex
open Values

open Assign (indexKey lengthKey)
open Iteration
variable {S : Type}

abbrev Entries := List (Nat × Value)

def put (call : Calls S) (h : Heap S) (i n : Nat) (v : Value) : Option (Heap S) := do
  guard (decide (n < Arrays.maxLength))
  guard (Indexed.read h i (indexKey n)).isSome
  let (.normal true,t) ← set call h i (indexKey n) v (.object i) h.nodes.length | none
  return t

def fill (call : Calls S) (i : ObjectId) : Heap S → Entries → Option (Heap S)
  | h,[] => some h
  | h,(n,x)::xs => do fill call i (← put call h i n x) xs

def Stored (call : Calls S) (h : Heap S) (i n : Nat) (v : Value) (t : Heap S) :=
  n < Arrays.maxLength ∧ (Indexed.read h i (indexKey n)).isSome = true ∧
    Set call h i (indexKey n) v (.object i) h.nodes.length (.normal true,t)

inductive Filled (call : Calls S) (i : ObjectId) : Heap S → Entries → Heap S → Prop
  | nil : Filled call i h [] h
  | more : Stored call h i n x t → Filled call i t xs u →
      Filled call i h ((n,x)::xs) u

variable {call : Calls S} {h t : Heap S} {i n : Nat} {v : Value} {o : Object} {xs : Entries}

theorem put_iff : put call h i n v = some t ↔ Stored call h i n v t := by
  constructor
  · intro ok
    unfold put at ok
    obtain ⟨_,lt,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,valid,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨⟨s,_⟩,update,rest⟩ := Assign.bind_some_iff.mp rest
    have small : n < Arrays.maxLength := by
      by_cases less : n < Arrays.maxLength
      · exact less
      · rw [decide_eq_false less] at lt; cases lt
    have data : (Indexed.read h i (indexKey n)).isSome = true := by
      cases hit : (Indexed.read h i (indexKey n)).isSome
      · rw [hit] at valid; cases valid
      · rfl
    cases s with
    | normal success =>
      cases success <;> cases rest
      exact ⟨small,data,set_iff.mpr update⟩
    | _ => cases rest
  · rintro ⟨lt,valid,wrote⟩
    rw [put,decide_eq_true lt,valid,set_iff.mp wrote]
    rfl

theorem fill_iff : fill call i h xs = some t ↔ Filled call i h xs t := by
  constructor
  · intro ok
    induction xs generalizing h with
    | nil => cases ok;exact .nil
    | cons x xs ih =>
      cases x
      rw [fill] at ok
      obtain ⟨_,step,next⟩ := Assign.bind_some_iff.mp ok
      exact .more (put_iff.mp step) (ih next)
  · intro ok
    induction ok with
    | nil => rfl
    | more put _ ih => rw [fill,put_iff.mpr put];exact ih

theorem Stored.commit (ok : Stored call h i n v t) :
    Commit h (indexKey n) v (.object i) t := by
  rcases ok.2.2.effects with denied | ⟨_,write,eq⟩ | ⟨_,_,_,_,_,setter,_⟩
  · cases denied
  · cases eq; exact write
  · have data := ok.2.1
    rw [Indexed.read,setter.run] at data
    cases data

theorem Filled.preserves (ok : Filled call i h xs t) (node : h.node i = some o) :
    ∃ z, t.node i = some z ∧ z.own lengthKey = o.own lengthKey ∧
      z.prototype = o.prototype ∧ z.extensible = o.extensible := by
  induction ok generalizing o with
  | nil => exact ⟨_,node,rfl,rfl,rfl⟩
  | more stored _ ih =>
    obtain ⟨_,_,_,_,_,_,eq,before,next,_,_,proto,ext,_,other,_⟩ := stored.commit.frame
    cases eq
    rw [node] at before
    cases before
    obtain ⟨_,found,len,parents,keep⟩ := ih next
    exact ⟨_,found,len.trans (other _ (Ne.symm (Arrays.indexKey_not_length stored.1))),
      parents.trans proto,keep.trans ext⟩

end JsProof.Objects.OrdinaryIndex

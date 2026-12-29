import Test262ArrayHighOps
import ObjectIteratorIndexedData

/-!
Read the result through ordinary descriptor search. The array comparison
observes length followed by every indexed value. The in operator uses
presence, so an existing property whose value is undefined is observable.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayHigh
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises same finish nat)
open Assignments (ascii)
open Assign (lengthKey indexKey)
open ArrayReserve (Size)
set_option exponentiation.threshold 4096
open ArrayReserve (Memory Locals src target ctor proto handler trap numeric)
open Iteration

structure State where
  heap : Memory
  value : Option V := none
  result : Option V := none

def resultId (s : State) : Option Nat :=
  match s.result with
  | some (.object i) => if 13 ≤ i then some i else none
  | _ => none

def check (s : State) : Probe → Option V
  | .source k => do
    guard (decide (s.heap.extra.form = .data))
    Indexed.read s.heap src k
  | .has k => do
    guard (decide (s.heap.extra.form = .data))
    let hit ← search s.heap src k s.heap.nodes.length
    return flag hit.isSome
  | .value => s.value
  | .resultSize => do Indexed.read s.heap (← resultId s) lengthKey

def Reads (h : Memory) (i : Nat) (k : Key) (v : V) :=
  Get ArrayReserve.invoke h i k (.object i) h.nodes.length (.normal v,h)

inductive Observed (s : State) : Probe → V → Prop where
  | property : s.heap.extra.form = .data → Reads s.heap src k v → Observed s (.source k) v
  | contains : s.heap.extra.form = .data → Search s.heap src k s.heap.nodes.length hit →
      Observed s (.has k) (flag hit.isSome)
  | returned : s.value = some v → Observed s .value v
  | length : resultId s = some i → Reads s.heap i lengthKey v → Observed s .resultSize v

theorem observed {s : State} {p : Probe} {v : V} (ok : check s p = some v) : Observed s p v := by
  cases p with
  | source =>
    obtain ⟨_,plain,hit⟩ := unpack ok
    exact .property (of_decide_eq_true (guarded plain)) (Indexed.get_data hit _)
  | has =>
    obtain ⟨_,plain,rest⟩ := unpack ok
    obtain ⟨_,path,e⟩ := unpack rest
    cases e
    exact .contains (of_decide_eq_true (guarded plain)) (search_iff.mpr path)
  | value => exact .returned ok
  | resultSize =>
    obtain ⟨_,i,hit⟩ := unpack ok
    exact .length i (Indexed.get_data hit _)

def items (h : Memory) (i : Nat) : Nat → List V → Bool
  | _,[] => true
  | j,v::xs => decide (Indexed.read h i (indexKey j) = some v) && items h i (j+1) xs

inductive Matches (h : Memory) (i : Nat) : Nat → List V → Prop where
  | nil : Matches h i j []
  | next : Reads h i (indexKey j) v → Matches h i (j+1) xs → Matches h i j (v::xs)

theorem matches_all {h : Memory} {i j : Nat} {vs : List V} (ok : items h i j vs = true) :
    Matches h i j vs := by
  induction vs generalizing j with
  | nil => exact .nil
  | cons _ _ ih =>
    rw [items,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact .next (Indexed.get_data ok.1 _) (ih ok.2)

def compareResult (s : State) (vs : List V) : Bool :=
  match resultId s with
  | none => false
  | some i => decide (Indexed.read s.heap i lengthKey = some (num vs.length)) &&
      items s.heap i 0 vs

def Compared (s : State) (vs : List V) :=
  ∃ i, resultId s = some i ∧ Reads s.heap i lengthKey (num vs.length) ∧ Matches s.heap i 0 vs

theorem compared {s : State} {vs : List V} (ok : compareResult s vs = true) : Compared s vs := by
  unfold compareResult at ok
  cases valid : resultId s with
  | none => rw [valid] at ok;cases ok
  | some i =>
    rw [valid] at ok
    obtain ⟨got,every⟩ := Bool.and_eq_true _ _ |>.mp ok
    exact ⟨i,valid,Indexed.get_data (of_decide_eq_true got) _,matches_all every⟩
end JsProof.Test262.ArrayHigh

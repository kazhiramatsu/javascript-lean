import Test262Reflexivity
import Test262ArraySortPairCompare

/-!
Elements are captured before the first comparator. Each mutation
precedes the subtraction. Changing the receiver can break comparison
consistency in ECMA-262 §23.1.3.30.1. Keep both permutations for the
deletion argument and name the increasing-order condition separately.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySortDelete
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text Reader)
open IteratorCells (State Memory plain literal)
open IteratorCells.Id (source arrayProto root control mapFn global)
open ArrayThis.Read (eq3 returned)
open ArrayThis (checkedField checked_get methodId)
open Assign (lengthKey indexKey)
open Assignments (ascii)
open ArraySort.Abort (Allowed)
open TypedArrays.Order (Query)
open ArraySortPair (data)
open ArraySort (SortKey Keyer)
open TypedArrays.Order.Abort (issue)
open ArraySortPair (Agreement)

set_option exponentiation.threshold 4096

def numeric := ArraySortPair.Program.numeric 2 1
def initial := numeric.items
def order (increasing : Bool) : List Nat := if increasing then [1,2] else [2,1]
def values (increasing : Bool) := (order increasing).map data

theorem perm (increasing : Bool) : (values increasing).Perm initial := by
  cases increasing
  · exact .refl _
  · exact .swap _ _ _

theorem exhaustive {xs : List V} (ok : xs.Perm initial) :
    ∃ increasing, xs = values increasing := by
  cases xs with
  | nil => cases ok.length_eq
  | cons a tail =>
    have head := ok.mem_iff.mp (List.Mem.head tail)
    change a ∈ [data 2,data 1] at head
    cases head with
    | head =>
      have rest : tail.Perm [data 1] := List.Perm.cons_inv ok
      exact ⟨false,congrArg (List.cons (data 2)) (List.perm_singleton.mp rest)⟩
    | tail _ last =>
      cases last with
      | head =>
        have rest : tail.Perm [data 2] := List.Perm.cons_inv (ok.trans (perm true).symm)
        exact ⟨true,congrArg (List.cons (data 1)) (List.perm_singleton.mp rest)⟩
      | tail _ no => cases no

theorem ascending : ArraySort.Ordered numeric.keyer initial (values true) :=
  ArraySort.sorted_iff.mp rfl

def Schedule (qs : List Query) := Allowed initial qs ∧ qs ≠ []

theorem possible : Schedule [(data 1,data 2)] := by
  refine ⟨?_,fun eq => nomatch eq⟩
  intro q inside
  cases inside with
  | head => exact ⟨.tail _ (.head _),.head _⟩
  | tail _ no => cases no

structure Answer (q : Query) : Prop where
  arguments : (issue q).receiver = .undef ∧ (issue q).args = [q.1,q.2]
  signed : Agreement numeric q.1 q.2

theorem answer {qs : List Query} (legal : Allowed initial qs) {q} (inside : q ∈ qs) :
    Answer q := by
  have full := ArraySortPair.binding (x:=2) (y:=1) (by kernel_rfl) qs legal q inside
  exact ⟨full.supplied,full.returned⟩

inductive Effects {α : Type} (change : α → α → Prop) : α → List Query → α → Prop
  | done : Effects change h [] h
  | more : change h t → Answer q → Effects change t qs u → Effects change h (q::qs) u

theorem continued {α : Type} {change : α → α → Prop} {h : α} (same : change h h)
    {qs : List Query} (legal : Allowed initial qs) : Effects change h qs h := by
  induction qs with
  | nil => exact .done
  | cons q qs ih =>
    exact .more same (answer legal (.head _)) (ih (fun _ m => legal _ (.tail _ m)))

theorem executed {α : Type} {change : α → α → Prop} {h t : α}
    (first : change h t) (same : change t t) {qs : List Query} (ok : Schedule qs) :
    Effects change h qs t := by
  cases qs with
  | nil => exact False.elim (ok.2 rfl)
  | cons q qs =>
    exact .more first (answer ok.1 (.head _))
      (continued same (fun _ m => ok.1 _ (.tail _ m)))

end JsProof.Test262.ArraySortDelete

import ObjectEnumerateDenseVisits
import ObjectEnumerateMarkers
import Test262Globals
import Test262EnumerateOwnFlagRead

/-!
The global inventory is independent of the input and assertion list.
All function and constructor names come from the standard arity table.
Variables introduced by the script need not be in this inventory.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.EnumerateGlobalMap
open Values Objects
open Objects.Enumerate (spelling)
open Assignments (ascii)

abbrev Program := List Text

def builtin (s : String) :=
  (Properties.intrinsicArity s).isSome ||
    ["globalThis","NaN","Infinity","undefined","Math","JSON","Reflect","Atomics"].contains s

def Known (k : Text) := ∃ name, builtin name = true ∧ ascii name = k

def Inventory (o : Object) := ∀ k, Known k → (o.own (.string k)).isSome = true

def recognized (k : Text) : Bool :=
  let name := String.ofList (k.map Char.ofNat)
  builtin name && decide (ascii name = k) && decide (k ≠ Markers.legacy)

def check (p : Program) :=
  decide (p.length ≤ Arrays.maxLength) && p.all recognized

theorem known {p : Program} (ok : p.all recognized = true) :
    ∀ k ∈ p, Known k ∧ k ≠ Markers.legacy := by
  induction p with
  | nil => intro _ mem; cases mem
  | cons head tail ih =>
    change (recognized head && tail.all recognized) = true at ok
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    intro k mem
    cases mem with
    | head =>
      obtain ⟨both,different⟩ := Bool.and_eq_true_iff.mp a
      obtain ⟨standard,text⟩ := Bool.and_eq_true_iff.mp both
      exact ⟨⟨_,standard,of_decide_eq_true text⟩,of_decide_eq_true different⟩
    | tail _ rest => exact ih b _ rest

theorem in_literal {v : Objects.Value} {p : Program} (mem : v ∈ p.map spelling) :
    ∃ s ∈ p, v = spelling s := by
  induction p with
  | nil => cases mem
  | cons k ks ih =>
    cases mem with
    | head => exact ⟨k,.head _,rfl⟩
    | tail _ rest =>
      obtain ⟨s,inside,eq⟩ := ih rest
      exact ⟨s,.tail _ inside,eq⟩

end JsProof.Test262.EnumerateGlobalMap

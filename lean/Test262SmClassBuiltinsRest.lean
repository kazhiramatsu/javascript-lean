import Test262SmClassBuiltinsRequests
import Test262SmSuperSpreadArray
import ObjectArrayLiteralIterator

/-!
Rest and spread use the indexed array iterator with full next, done and value observations. A projection of the unchanged source is valid after each consumption. The typed roster uses the same mechanism.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassBuiltins
open Objects
open GeneratorMeta (ascii V key flag num str)
open TypedArrays (Element)

open GeneratorMeta (fn link)
open FunctionNew (Store deny)
open Objects.Iteration
open SmSuperDispatch (Form Plan Invoked forwards)

open SmSuperSpread (Spread symbol)
open Assign (indexKey)

-- An independent projection retains the pristine array and iterator
-- prototypes, input object 8, and all nine typed constructor identities.
def typedObject (e : Element) := fn 1 e.name 3
def population : Store :=
  ⟨SmSuperSpread.initial.nodes ++ [{prototype:=some 0}] ++ Columns.map typedObject,()⟩
def columns : List V :=
  [.object 9,.object 10,.object 11,.object 12,.object 13,.object 14,.object 15,.object 16,.object 17]
def row (xs : List V) := Arrays.build (some 4) xs.length (xs.map some)
def page (xs : List V) := (population.allocate (row xs)).2

theorem absent (xs : List V) (i : Nat) :
    (Object.mk none true (Arrays.cells i (xs.map some))).own symbol = none := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    change (if symbol = indexKey i then some (Descriptor.fresh x)
      else (Object.mk none true (Arrays.cells (i+1) (xs.map some))).own symbol) = none
    have no : symbol ≠ indexKey i := fun hit => nomatch hit
    rw [ite_eq_right no]
    exact ih _

structure Expanded (xs : List V) : Prop where
  source : SmSuperSpread.Allocated population xs 18 (page xs)
  drain : ∃ t, Spread (page xs) 18 xs.length xs t ∧
    t.heap.node 18 = some (row xs) ∧ t.cursor.source = none

theorem expands {xs : List V} (size : xs.length ≤ Arrays.maxLength) : Expanded xs := by
  have node : (page xs).node 18 = some (row xs) := rfl
  have made : Arrays.literal (some SmSuperSpread.layout.array) (xs.map some) = some (row xs) := by
    rw [Arrays.literal,List.length_map,ite_eq_left size];rfl
  have fresh : SmSuperSpread.Allocated population xs 18 (page xs) :=
    ⟨⟨_,made,rfl,node⟩,population.allocate_fresh (row xs),fun _ _ was => Heap.allocate_preserves was (row xs)⟩
  have lookup : Search (page xs) 18 symbol 2 (some ⟨4,.data (.object 5) true false true⟩) :=
    .parent node (absent xs 0) rfl (.own (o:=SmSuperSpread.arrayProto) rfl rfl)
  have read : Indexed.read (page xs) 18 symbol = some (.object 5) := by
    have fuel : 2 ≤ (page xs).nodes.length := by exact (by decide : 2 ≤ 19)
    rw [Indexed.read,(lookup.mono fuel).run]
    rfl
  have slots : ∀ i v, ArrayJoin.item xs i = some v →
      (row xs).own (indexKey (0+i)) = some (.fresh v) := by
    intro i v hit
    rw [Nat.zero_add]
    exact ArrayJoin.Dense.property id size hit
  obtain ⟨t,steps,keep,closed⟩ := Indexed.Literal.suffix SmSuperSpread.layout
      (Heap.allocate_preserves node SmSuperSpread.iterator) (n:=xs.length) rfl
      (Nat.le_trans size (by decide)) (Nat.zero_add _).symm slots
  exact ⟨fresh,t,⟨read,rfl,steps,Nat.lt_succ_self _⟩,keep,closed⟩

inductive Site where
  | toExplicit | newExplicit | super | toSiblings | newFirst | newSecond

def sites : List Site := [.toExplicit,.newExplicit,.super,.toSiblings,.newFirst,.newSecond]

-- Expansion projects out the fresh iterators beyond each completed
-- call. toExplicit and toSiblings reuse the same outer rest parameter,
-- and newFirst and newSecond reuse the siblings helper's parameter.
inductive Relays (xs : List V) : List Site → Prop where
  | nil : Relays xs []
  | cons (site : Site) : Expanded xs → Relays xs rest → Relays xs (site::rest)

theorem relays (j : Job) : Relays j.values sites := by
  have step := expands (Nat.le_trans (width j) (by decide))
  exact .cons _ step (.cons _ step (.cons _ step (.cons _ step (.cons _ step (.cons _ step .nil)))))

end JsProof.Test262.SmClassBuiltins

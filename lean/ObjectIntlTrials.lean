import ObjectIntlGetterArray
import ObjectArrayLiteralIterator

/-!
A dense passive input array and inherited default values iterator,
with a separately checked case for each primitive element. Cases cannot
mutate the array, prototype or iterator in this projection. The
per-element obligation is independent of any locale-data choice.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Options.Trials
open Iteration
open Loop (array initial layout)

structure Input (symbol : SymbolId) (xs : List Value) : Prop where
  literal : Arrays.literal (some 7) (xs.map some) = some (array xs)
  getIterator : ∀ call, Get call (initial symbol xs) 8 (.symbol symbol) (.object 8)
    2 (.normal (.object 9),initial symbol xs)
  next : ∀ call, Get call (initial symbol xs) 12 (field "next") (.object 12)
    2 (.normal (.object 11),initial symbol xs)
  steps : ∃ z, Indexed.Collected (Indexed.plain layout) (Indexed.start (initial symbol xs) 8 .value) xs z ∧
    z.heap.node 8 = some (array xs) ∧ z.cursor.source = none

theorem materialized (symbol : SymbolId) (xs : List Value) (small : xs.length ≤ Arrays.maxLength) :
    Input symbol xs := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [Arrays.literal,List.length_map,ite_eq_left small]; rfl
  · intro call
    exact ⟨some ⟨7,.data (.object 9) true false true⟩,
      .parent (o:=array xs) rfl (Loop.own _ _) rfl
        (.own (o:={prototype:=some 0,properties:=[(.symbol symbol,.data (.object 9) true false true)]})
          rfl (Object.own_put ({prototype:=some 0} : Object) _ _)),.data⟩
  · intro call
    exact ⟨some ⟨10,.data (.object 11) true false true⟩,
      .parent (o:={prototype:=some 10}) rfl rfl rfl
        (.own (o:={prototype:=some 0,properties:=[(field "next",.data (.object 11) true false true)]}) rfl rfl),
      .data⟩
  · have node : (initial symbol xs).node 8 = some (array xs) := rfl
    refine Indexed.Literal.suffix layout node (n:=xs.length) rfl
      (Nat.le_trans small (by decide)) (Nat.zero_add _).symm ?_
    intro i v hit
    rw [Nat.zero_add]
    have size : (xs.map some).length ≤ Arrays.maxLength := by rw [List.length_map]; exact small
    have slots : (array xs).own (Assign.indexKey i) =
        (ArrayJoin.Dense.array id xs).own (Assign.indexKey i) := by
      have bound := Nat.lt_of_lt_of_le (ArrayJoin.Dense.slot id hit).1 small
      change (Arrays.build _ _ (xs.map some)).own _ =
        (Arrays.build _ _ (xs.map some)).own _
      rw [Arrays.build_slot _ _ size bound,Arrays.build_slot _ _ size bound]
    exact slots.trans (ArrayJoin.Dense.property id small hit)

end JsProof.Objects.Intl.Options.Trials

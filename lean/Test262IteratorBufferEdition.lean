import Test262IteratorBufferData

/-!
In ECMA-262 (2025) the increment occurs after yielding the item.
Here the cursor records the index on entry to the next request.
Ordinary reads of a live, isolated block commute with that increment,
so the 2026 slot machine also models the 2025 generator steps.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorBuffer
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum)
open Iteration
open Indexed (Cursor)
open IteratorObjects (iteratorKey nextKey accepts)
open IteratorResult (doneKey valueKey)
open IteratorPlan (staticRead)
open StringScripts (World proto getter)
open BoxedBrand (link)
open IteratorIndexed (Method Level Engine State initial layout base invoke request inherited)
open KeyedTable.Read (number)
open TypedArrays (Fixed Element)
open ByteConversions (Column atIndex)
open TypedArrayIndex (Snapshot Filled exactCell)
open DataViews (Bytes zeros)
open Indexed (next perform finish advance emit select stopped)

variable (a : Fixed) (little : Bool) (last : Bytes)

def delayed (w : Level) : Option (Indexed.Answer StringScripts.State) :=
  match w.cursor.source with
  | none => some (finish layout w)
  | some i => do
    let (len,t) ← length a w i
    if len ≤ ArraySearch.limit then
      if w.cursor.index < len then
        let (v,u) ← select (physical a little last) i w.cursor.index t w.cursor.kind
        let (id,z) := emit layout u v false
        return (id,advance z w.cursor.index)
      else return finish layout (stopped t)
    else none

theorem commutes (w : Level) (i n : Nat) (k : Indexed.Kind) :
    (do
      let (v,t) ← select (physical a little last) i n w k
      let (id,u) := emit layout t v false
      return (id,advance u n)) =
    (do
      let (v,t) ← select (physical a little last) i n (advance w n) k
      return emit layout t v false) := by
  cases k with
  | key => rfl
  | value | entry =>
    unfold Indexed.select
    dsimp only [physical,Indexed.advance]
    cases access a little last i n <;> rfl

theorem agrees (w : Level) :
    delayed a little last w = next (physical a little last) w := by
  unfold delayed next
  cases w.cursor.source with
  | none => rfl
  | some i =>
    dsimp only [physical]
    cases length a w i with
    | none => rfl
    | some pair =>
      obtain ⟨len,t⟩ := pair
      dsimp only [Bind.bind,Option.bind]
      rw [perform]
      by_cases small : len ≤ ArraySearch.limit
      · rw [ite_eq_left small,ite_eq_left small]
        by_cases before : w.cursor.index < len
        · rw [ite_eq_left before,ite_eq_left before]
          exact commutes a little last t i w.cursor.index w.cursor.kind
        · rw [ite_eq_right before,ite_eq_right before];rfl
      · rw [ite_eq_right small,ite_eq_right small]
end JsProof.Test262.IteratorBuffer

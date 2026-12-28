import Test262TypedCtorNewProjection
import ObjectArrayCreate
import Test262TypedCtorProtoRealm

/-!
Concrete object fields and dense array literals. Absent
@@iterator on the ordinary record selects array-like initialization.
The data projection preserves source order, including index zero.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorNew
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (Layout target targetId bufferId)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts FamilyZero)
open TypedCallback.Read (binding raises simple same finish array nat)
open TypedCtorProto.Read (ending)

open Arrays (literal build lengthOf maxLength)
open Assign (indexKey)
open TypedCtorProto (calls)

def recordObject (a b c : Datum) : Object :=
  { prototype := some 0
    properties := [(key "0",.fresh (.primitive a)),(key "1",.fresh (.primitive b)),
      (key "2",.fresh (.primitive c)),(key "length",.fresh (num 3))] }

def recordHeap (a b c : Datum) : World := ⟨[{},recordObject a b c],()⟩

def Record (a b c : Datum) :=
  let h := recordHeap a b c
  let property := fun name value => Get calls h 1 (key name) (.object 1) 2 (.normal value,h)
  Get calls h 1 (.symbol 0) (.object 1) 2 (.normal .undef,h) ∧
  property "length" (num 3) ∧ property "0" (.primitive a) ∧
  property "1" (.primitive b) ∧ property "2" (.primitive c)

theorem record_reads (a b c : Datum) : Record a b c :=
  ⟨get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl⟩

def slots (xs : Column) : Arrays.Slots := xs.map fun x => some (.primitive x)

theorem indexed (xs : Column) (i : Nat) :
    Arrays.slot (slots xs) i = (atIndex xs i).map Objects.Value.primitive := by
  induction xs generalizing i with
  | nil => rfl
  | cons a rest ih => cases i with
    | zero => rfl
    | succ n => exact ih n

def Dense (xs : Column) : Prop :=
  ∃ a, literal (some 0) (slots xs) = some a ∧ lengthOf a = some (xs.length,true) ∧
    ∀ i x, atIndex xs i = some x →
      Get calls ⟨[{},a],()⟩ 1 (indexKey i) (.object 1) 2
        (.normal (.primitive x),⟨[{},a],()⟩)

theorem dense (xs : Column) (small : xs.length ≤ 4096) : Dense xs := by
  have size : (slots xs).length = xs.length := List.length_map _
  have limit : xs.length ≤ maxLength := Nat.le_trans small (by decide)
  have made : literal (some 0) (slots xs) = some (build (some 0) xs.length (slots xs)) := by
    rw [literal,size,ite_eq_left limit]
  refine ⟨_,made,Arrays.build_length _ _ limit,?_⟩
  intro i x present
  have inside := TypedArrayIndex.in_range.mp ⟨x,present⟩
  have element := Arrays.literal_slot made i (Nat.lt_of_lt_of_le inside limit)
  rw [indexed,present] at element
  exact ⟨_,.own rfl element,.data⟩
end JsProof.Test262.TypedCtorNew

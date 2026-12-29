import ObjectArrayEdit

/-!
ECMA-262 (2025) §§23.1.3.22–23 and 37. Large array-like lengths do
not require dense allocation. Preserve heaps across a successful
effectful length read, endpoint get, deletion and numeric length Set.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Objects.ArrayEnds.Limit
open ArraySearch (Offset limit toLength)
open ArrayEdit (measure Action)
open ArrayUpdate (Executes)

variable {S : Type} {ops : ArrayEdit.Ops S} {h a b c z : Heap S}
  {i n : Nat} {x : Offset} {item : Value}

/-- The index uses the string form. The value installed in length is a Number. -/
theorem popped
    (length : measure ops h i = some (.normal x,a)) (size : toLength x = n+1)
    (got : ops.base.get a i (Assign.indexKey n) = some (.normal item,b))
    (removed : ops.erase b i (Assign.indexKey n) = some (.normal (),c))
    (wrote : ops.put c i Assign.lengthKey (ArrayCallback.indexValue n) = some (.normal (),z)) :
    Executes ops h ⟨.ends .pop,.object i,[]⟩ (.normal item,z) 2 := by
  let p := remove i n n item
  have prepared : prepare ops h .pop (.object i) [] = some (.normal p,b) := by
    rw [captured (i:=i) (t:=h) rfl length,size]
    exact read_value got
  have planned := ArrayUpdate.ends_setup.mpr prepared
  have schedule : (ArrayUpdate.Plan.ends p).script = [.erase i n,.resize i n] := pop i n item
  have steps : ArrayEdit.Steps ops b (ArrayUpdate.Plan.ends p).script
      ⟨.normal (),z,[.erase i n,.resize i n]⟩ := by
    rw [schedule]
    exact .more (a := .erase i n) removed (.more (a := .resize i n) wrote .done)
  have result := Executes.ready planned steps
  rw [schedule] at result
  exact result

theorem full (length : measure ops h i = some (.normal x,a)) (size : toLength x = limit)
    (v : Value) (vs : List Value) :
    Executes ops h ⟨.ends .push,.object i,v::vs⟩ (.typeError,a) 0 ∧
    Executes ops h ⟨.ends .unshift,.object i,v::vs⟩ (.typeError,a) 0 := by
  have excess : limit + (v::vs).length > limit := Nat.lt_add_of_pos_right (Nat.zero_lt_succ _)
  have push : prepare ops h .push (.object i) (v::vs) = some (.typeError,a) := by
    rw [captured (i:=i) (t:=h) rfl length,size]
    exact overflow excess
  have prepend : prepare ops h .unshift (.object i) (v::vs) = some (.typeError,a) := by
    rw [captured (i:=i) (t:=h) rfl length,size]
    exact overflow excess
  constructor
  · apply Executes.typeError
    rw [ArrayUpdate.prepare];dsimp only;rw [push];rfl
  · apply Executes.typeError
    rw [ArrayUpdate.prepare];dsimp only;rw [prepend];rfl

theorem empty_unshift (length : measure ops h i = some (.normal x,a))
    (wrote : ops.put a i Assign.lengthKey (ArrayCallback.indexValue (toLength x)) =
      some (.normal (),z)) :
    Executes ops h ⟨.ends .unshift,.object i,[]⟩ (.normal (ArrayCallback.indexValue (toLength x)),z) 1 := by
  let n := toLength x
  let p := insert i n 0 []
  have prepared : prepare ops h .unshift (.object i) [] = some (.normal p,a) := by
    rw [captured (i:=i) (t:=h) rfl length]
    exact permitted (ArraySearch.length_bounded _)
  have planned := ArrayUpdate.ends_setup.mpr prepared
  have schedule : (ArrayUpdate.Plan.ends p).script = [.resize i n] := unshift_empty i n
  have steps : ArrayEdit.Steps ops a (ArrayUpdate.Plan.ends p).script
      ⟨.normal (),z,[.resize i n]⟩ := by
    rw [schedule]
    exact .more (a := .resize i n) wrote .done
  have result := Executes.ready planned steps
  rw [schedule] at result
  exact result

end JsProof.Objects.ArrayEnds.Limit

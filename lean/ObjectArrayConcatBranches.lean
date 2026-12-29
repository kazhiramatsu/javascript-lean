import ObjectArrayConcatIndexed

/-!
The same object occurs twice in the no-override call. The override
call copies each present slot and reserves a hole for every absent
slot, using the public length even beyond the true buffer extent.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Objects.ArrayConcat.Indexed
open Assign (lengthKey indexKey)
open ArrayRange (Steps)
open Arrays (maxLength indexKey_parses indexKey_not_length)

set_option exponentiation.threshold 4096
set_option maxRecDepth 8000

theorem empty (s : Input) (enabled : Bool) :
    select (ops s enabled) fresh 0 (.object 0) =
      some (.normal (.spread 0 0),fresh) := rfl

theorem selectedView {s : Input} (bound : s.declared ≤ maxLength) :
    select (ops s true) fresh 0 (.object 1) =
      some (.normal (.spread 1 s.declared),fresh) := by
  have small : s.declared ≤ ArraySearch.limit := Nat.le_trans bound (by decide)
  have yes : spreadable (ops s true) fresh 1 = some (.normal true,fresh) := rfl
  have size : ArrayEdit.measure (edit s true) fresh 1 =
      some (.normal (ArraySearch.truncate (.ofNat s.declared)),fresh) := rfl
  have chunk := measured yes size
  rw [ArraySearch.length_nat small] at chunk
  rw [select,chunk]
  simp only [Option.bind,Outcome.bind,Chunk.width,Nat.zero_add]
  exact ite_eq_left small

def SameObjectTwice (s : Input) :=
  ∃ h : Memory, Executes (ops s false) fresh (.object 0) [.object 1,.object 1]
    (.normal (.object 2),h) 2 ∧ h.extra.size = ArrayCallback.indexValue 2 ∧
    h.extra.own 0 = some (.object 1) ∧ h.extra.own 1 = some (.object 1) ∧
    ∀ j, 2 ≤ j → h.extra.own j = none

theorem paired (s : Input) : SameObjectTwice s := by
  let a := place fresh 0 (.object 1)
  let b := place a 1 (.object 1)
  let h := resized b (ArrayCallback.indexValue 2)
  refine ⟨h,.run (i:=0) (target:=2) (t:=fresh) rfl ?_,rfl,rfl,rfl,?_⟩
  · refine .more (empty s false) .done ?_
    have first : select (ops s false) fresh 0 (.object 1) =
        some (.normal (.item (.object 1)),fresh) := rfl
    have second : select (ops s false) a 1 (.object 1) =
        some (.normal (.item (.object 1)),a) := rfl
    exact .more first (.more rfl .done) (.more second (.more rfl .done) (.done rfl))
  · intro j ge
    change (if j = 1 then some (Value.object 1) else
      if j = 0 then some (Value.object 1) else none) = none
    rw [ite_eq_right (Nat.ne_of_gt ge),ite_eq_right (Nat.ne_of_gt
      (Nat.lt_trans (show 0 < 1 by decide) ge))]

def Expanded (s : Input) :=
  ∃ h : Memory, Executes (ops s true) fresh (.object 0) [.object 1]
    (.normal (.object 2),h) s.declared ∧
    h.extra.size = ArrayCallback.indexValue s.declared ∧ tracks s s.declared h

theorem expanded {s : Input} (bound : s.declared ≤ maxLength) : Expanded s := by
  obtain ⟨h,actions,output⟩ := copied s bound
  refine ⟨resized h (ArrayCallback.indexValue s.declared),
    .run (i:=0) (target:=2) (t:=fresh) rfl ?_,rfl,output⟩
  refine .more (empty s true) .done (.more (selectedView bound) actions ?_)
  simp only [Chunk.width,Nat.zero_add]
  exact .done rfl

theorem holes {s : Input} {h : Memory} (kept : tracks s s.declared h)
    {i : Nat} (beyond : s.width ≤ i) : h.extra.own i = none := by
  rw [kept,Input.slot,ite_eq_right (Nat.not_lt.mpr beyond)]
  split <;> rfl

end JsProof.Objects.ArrayConcat.Indexed

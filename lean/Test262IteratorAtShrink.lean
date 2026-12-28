import Test262IteratorAtAccess
import ObjectDataViewIndex

/-!
The argument side effect is measured in bytes, even for views with
multiple bytes per element. A fixed view can become out of bounds.
A tracking view can remain valid but lose the requested cell.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorAt
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorResizeCallback (State Memory emitted cells concrete normalize)
open IteratorStable (Setup Rule Write Mutation Action Engine)
open IteratorRegrow (Views)
open IteratorSearch (Edit start update argument)
open KeyedTable.Read (take datum Reader Atom number)
open IteratorResize.Read (nat name width)
open Assign (lengthKey indexKey)

def Shrink.region (c : Shrink) := IteratorSearch.view c.fixed c.initial
def Shrink.edit (c : Shrink) : Edit := ⟨c.bytes,c.relative⟩
def Shrink.block (c : Shrink) (e : Element) := extent e c.initial zeros

def Shrink.context (c : Shrink) (le : Bool) (e : Element) : Context :=
  ⟨c.region,e,le,c.block e,Resizable.resized 0 (c.block e) c.bytes,c.edit⟩

def Shrink.lost (c : Shrink) (k : Nat) :=
  if c.fixed then decide (c.bytes < c.initial) else decide (c.bytes ≤ k)

def Shrink.check (c : Shrink) : Bool :=
  decide (c.initial ≤ 8 ∧ c.wanted = .undef) &&
    match ArrayRange.index c.initial (ArraySearch.truncate c.relative) with
    | some k => c.lost k
    | none => false

variable {c : Shrink} {k : Nat}

theorem limited (lost : c.lost k = true) (lt : k < c.initial) : c.bytes < c.initial := by
  unfold Shrink.lost at lost
  cases mode : c.fixed <;> rw [mode] at lost
  · exact Nat.lt_of_le_of_lt (of_decide_eq_true lost) lt
  · exact of_decide_eq_true lost

theorem start_length (small : c.initial ≤ 8) (e : Element) (le : Bool) :
    (c.context le e).size start = c.initial := by
  change (c.region.record e (extent e c.initial zeros)).length.getD 0 = _
  rw [IteratorResizeCallback.length_read (IteratorStable.empty_image e le small),
    IteratorResizeCallback.cells,Shrink.region,IteratorSearch.view]
  cases c.fixed <;> simp only [Region.length,Region.endPos,IteratorStable.empty,
    Bool.false_eq_true,ite_false,ite_true,Option.getD_none,Option.getD_some,
    Nat.zero_add,Nat.sub_zero,Nat.le_refl,Nat.zero_le]

theorem live_limit (lost : c.lost k = true) (e : Element) (le : Bool) :
    (c.context le e).size (update start) ≤ k := by
  let t := Resizable.resized 0 (c.block e) c.bytes
  change (c.region.record e t).length.getD 0 ≤ k
  unfold Shrink.lost at lost
  unfold Shrink.region IteratorSearch.view
  cases mode : c.fixed <;> rw [mode] at lost
  · let v := (Region.mk 0 none).view e
    change (TypedArrays.Witness.mk owner v (.live c.bytes)).length.getD 0 ≤ k
    have fits : v.offset ≤ c.bytes := by
      change 0 * e.bytes ≤ c.bytes
      rw [Nat.zero_mul]
      exact Nat.zero_le _
    rw [TypedArrays.tracking_length (show v.fixed = none from rfl) fits]
    have le : (c.bytes - v.offset) / e.bytes ≤ c.bytes - v.offset := by
      have sum := Nat.div_add_mod (c.bytes - v.offset) e.bytes
      have low := Nat.le_add_right (e.bytes * ((c.bytes - v.offset) / e.bytes))
        ((c.bytes - v.offset) % e.bytes)
      rw [sum] at low
      exact Nat.le_trans (Nat.le_mul_of_pos_left _ e.positive) low
    exact Nat.le_trans le (Nat.le_trans (Nat.sub_le ..) (of_decide_eq_true lost))
  · let r := Region.mk 0 (some c.initial)
    have short := Nat.lt_of_lt_of_le (of_decide_eq_true lost)
      (Nat.le_mul_of_pos_right c.initial e.positive)
    have bad : (r.record e t).outOfBounds = true := by
      apply decide_eq_true
      right
      change c.bytes < 0*e.bytes + c.initial*e.bytes
      rw [Nat.zero_mul,Nat.zero_add]
      exact short
    change (r.record e t).length.getD 0 ≤ k
    rw [(TypedArrays.out_of_bounds bad).1]
    exact Nat.zero_le _

theorem position_lost (hit : ArrayRange.index c.initial (ArraySearch.truncate c.relative) = some k)
    (lost : c.lost k = true) (le : Bool) (e : Element) :
    (c.context le e).result (update start) c.initial c.relative = .undef := by
  rw [Context.result,hit]
  exact missing (le:=le) (live_limit lost e le)
end JsProof.Test262.IteratorAt

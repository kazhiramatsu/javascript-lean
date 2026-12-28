import Test262IteratorAtShrink

/-!
An in-range lookup stays in the lookup branch after the side effect.
An invalid post-resize element therefore returns undefined via Get,
even though an earlier out-of-range branch has the same result value.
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

structure Ordered (c : Shrink) (le : Bool) (e : Element) : Prop where
  setup : (c.region.view e).offset % e.bytes = 0 ∧
    (c.region.view e).Fits (c.initial*e.bytes)
  image : Image e le (IteratorStable.empty c.initial) (c.block e)
  captured : (c.context le e).size start = c.initial
  converted : Conversion.Exotic.Converts c.edit.methods Symbols.Constant.toPrimitive.id start
    (some .number) (.object argument) (.normal (.primitive (.number c.relative)),update start)
  index : DataViews.toIndex (.ofNat c.bytes) = .ok c.bytes
  resized : Resizable.Resize 0 (c.block e) c.bytes true (true,(c.context le e).after)
  branch : ∃ k, ArrayRange.index c.initial (ArraySearch.truncate c.relative) = some k ∧
    k < c.initial ∧ (c.context le e).size (update start) ≤ k ∧
    (c.context le e).ops.get (update start) owner (indexKey k) =
      some (.normal .undef,update start)
  result : (c.context le e).Executed (.object argument) (update start) (.primitive c.wanted)

variable {c : Shrink}

theorem checked (ok : c.check = true) (le : Bool) (e : Element) : Ordered c le e := by
  rw [Shrink.check,Bool.and_eq_true,decide_eq_true_iff] at ok
  obtain ⟨⟨small,undef⟩,valid⟩ := ok
  cases hit : ArrayRange.index c.initial (ArraySearch.truncate c.relative) with
  | none => rw [hit] at valid;cases valid
  | some k =>
    rw [hit] at valid
    have lt := ArrayRange.index_lt hit
    have bytes := Nat.le_trans (Nat.le_of_lt (limited valid lt)) small
    have fits : c.bytes ≤ (c.block e).maximum :=
      Nat.le_trans bytes (Nat.le_mul_of_pos_right 8 e.positive)
    have ready : c.region.endPos ≤ c.initial := by
      unfold Shrink.region IteratorSearch.view Region.endPos
      cases c.fixed <;> simp only [Bool.false_eq_true,ite_false,ite_true,Option.getD_none,
        Option.getD_some,Nat.zero_add,Nat.le_refl,Nat.zero_le]
    have recorded := start_length small e le
    have missingPosition := live_limit valid e le
    refine ⟨IteratorResize.construct ready e,IteratorStable.empty_image e le small,recorded,
      IteratorSearch.valueOf c.edit,DataViews.index_natural (Nat.le_trans bytes (by decide)),
      .transferred fits,⟨k,hit,lt,missingPosition,?_⟩,?_⟩
    · have noValue : (c.context le e).load (update start) k = .undef :=
        missing (le:=le) missingPosition
      rw [read_key (Nat.lt_of_lt_of_le lt (Nat.le_trans small (by decide))),noValue]
    · have step := rechecked recorded small (IteratorSearch.change c.edit)
      change (c.context le e).Executed _ _
        ((c.context le e).result (update start) c.initial c.relative) at step
      rw [position_lost hit valid] at step
      rw [undef]
      exact step
end JsProof.Test262.IteratorAt

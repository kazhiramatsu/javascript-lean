import Test262IteratorFillResizeBounds
import Test262IteratorResizeSliceEffects

/-!
One callback for every placement of valueOf. A BigInt conversion in
the wrapper occurs before Array.prototype.fill captures the length.
The numeric value itself reaches TypedArraySetElement unchanged.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorFillResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorResizeCallback (State Memory Plan initial emitted cells concrete)
open IteratorStable (Rule Write Mutation)
open IteratorSearch (Edit argument start update)
open KeyedTable.Read (take text word datum Reader Atom number)
open IteratorResize.Read (nat name width)
open Assign (lengthKey indexKey)
open IteratorResizeCallback (normalize)
open IteratorResizeCallback.Read (same compare items)
open TypedArrayWrite (Layout)
open IteratorResizeEdit (fixed gather gathered Gathered)


variable {c : Case} {e : Element} {le : Bool} {pre post : Block}

theorem executed (h : Limits c) (before : Image e le c.source pre)
    (after : Image e le c.result post) :
    let big := (format e).big
    ArrayRange.Executes (ops c e le pre post) (c.begin big) (c.request big)
      (.normal (.object owner),update start) (c.count big) := by
  dsimp only
  let big := (format e).big
  have steps : ArrayRange.Steps (ops c e le pre post) (c.inStore big) (c.plan big).script
      (.normal (),update start) := by
    by_cases early : c.early big = true
    · have yes := (Bool.and_eq_true_iff.mp early).2
      have late : c.during big = false := by
        rw [Case.during,yes,Bool.not_true,Bool.and_false]
      rw [Case.inStore,late,Case.plan,Case.count,early]
      exact .done
    · have fits : c.first < Arrays.maxLength := Nat.lt_of_lt_of_le h.first
        (Nat.le_trans h.small (by decide))
      rw [Case.plan,Case.count,ite_eq_right early,ite_eq_right early]
      exact .more (write h.shrink after pre fits) .done
  have run := ArrayRange.Executes.ready (prepared h before after big) steps
  have work : (c.plan big).script.length = c.count big := by
    rw [Case.plan,ArrayRange.Plan.script,List.length_map,List.length_range]
  rw [work] at run
  exact run

structure Complete (c : Case) (le : Bool) (e : Element) : Prop where
  bounds : Limits c
  alignment : ((fixed c.original).view e).offset % e.bytes = 0 ∧
    ((fixed c.original).view e).Fits (c.original*e.bytes)
  helper : ∀ derived, IteratorLocate.helper e derived c.value = some (emitted (format e).big c.value)
  exact : (Number.ofNat c.value).finiteUnits = some (false,c.value * 2^1074)
  callback : Conversion.Exotic.Converts c.edit.methods Symbols.Constant.toPrimitive.id
    start (some .number) (.object argument) (.normal (.primitive (.number c.edit.value)),update start)
  index : DataViews.toIndex (.ofNat (c.reduced*e.bytes)) = .ok (c.reduced*e.bytes)
  execution :
    let pre := extent e c.original zeros
    let big := (format e).big
    Image e le c.source pre ∧ ∃ post,
      Resizable.Resize 0 pre (c.reduced*e.bytes) true (true,post) ∧
      Image e le c.result post ∧
      ArrayRange.Executes (ops c e le pre post) (c.begin big) (c.request big)
        (.normal (.object owner),update start) (c.count big) ∧
      Gathered e le c.result post c.want

theorem complete (ok : c.check = true) (le : Bool) (e : Element) : Complete c le e := by
  obtain ⟨good,want⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨small,shrink,single,fits,value⟩ := of_decide_eq_true good
  have h : Limits c := ⟨small,shrink,single,fits,value⟩
  have size := Nat.le_trans (Nat.le_of_lt shrink) small
  have before : Image e le c.source (extent e c.original zeros) :=
    IteratorStable.empty_image e le small
  obtain ⟨post,effect,after⟩ := before.change size
  refine ⟨h,?_,fun derived => IteratorLocate.helper_kind e derived _,
    Number.natural_exact (Nat.le_trans (Nat.le_of_lt value) (by decide)),
    IteratorSearch.valueOf _,IteratorResizeSlice.index size e,before,post,effect,after,
    executed h before after,gathered after want⟩
  apply IteratorResize.construct
  change 0+c.original ≤ c.original
  rw [Nat.zero_add]
  exact Nat.le_refl _
end JsProof.Test262.IteratorFillResize

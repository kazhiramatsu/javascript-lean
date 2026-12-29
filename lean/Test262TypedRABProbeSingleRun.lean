import Test262TypedRABProbeSingleRead
import Test262TypedRABProbeBranch
import Test262TypedGetterObserve

/-!
Capture the live length before ToIntegerOrInfinity. On the normal path,
valueOf returns after the shrink has made every indexed property missing.
includes still probes the captured range. The search may start outside
this range, in which case no element is read. The zero-capacity witness
may be invalid for a nonzero offset. The length getter then returns zero.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABProbe
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayResize (format)
open Resizable (Block)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorResizeCallback (State Memory emitted concrete)
open IteratorSearch (Case Edit Assertion entry start update argument)
open ArraySearch (Method Trail)
open KeyedTable.Read (take word datum Reader number)
open IteratorResize.Read (nat name)
open TypedArrays.Search (Input Backing Invoked Matched)

namespace Single

open TypedArrayStates (Layout inherited_getter)
open TypedArrayBrands (number)
open TypedGetter (Returned)
open TypedRABCallback (validated)

def Program.region (p : Program) : Region := ⟨p.offset,none⟩
def Program.edit (p : Program) : Edit := ⟨0,p.position⟩
def Program.window (p : Program) :=
  ArraySearch.window .includes p.count (some (ArraySearch.truncate p.position))

def Program.expected (p : Program) : V :=
  ArraySearch.answer .includes (TypedArrays.Search.result .includes .undef
    (fun _ => none) p.window)

def verify (p : Program) : Bool :=
  decide (p.size ≤ 8 ∧ p.size ≤ p.maximum ∧ p.maximum ≤ 4096 ∧
    p.region.length p.size = some p.count ∧ 0 < p.count ∧
    p.expected = .primitive (.flag p.answer) ∧ p.final = 0)

def Program.block (p : Program) (e : Element) : Block :=
  ⟨p.size*e.bytes,p.maximum*e.bytes,DataViews.zeros⟩

def Program.current (p : Program) (e : Element) (h : Memory) :=
  select h (p.block e) (Resizable.resized 0 (p.block e) 0)

def Program.layout (p : Program) (e : Element) : Layout := ⟨e,p.offset*e.bytes,none⟩

def Program.input (p : Program) (e : Element) (le : Bool) : Input Memory :=
  ⟨.includes,.undef,fun h => (p.region.record e (p.current e h)).length,
    convert p.edit,fun h => concrete p.region e le (p.current e h)⟩

def Program.backing (p : Program) (e : Element) : Backing Memory State :=
  ⟨fun h => IteratorLocate.ops p.region
    (IteratorStable.empty (if h.extra.resized then 0 else p.size)) (format e).big,id,owner⟩

variable {p : Program} {e : Element} {le : Bool}

theorem getter {b : Block} {n : Nat} (len : (p.region.record e b).length.getD 0 = n) :
    Returned (p.layout e) (.live b.size) .length (number n) := by
  rw [← len]
  exact inherited_getter (result:=.returned (number _)) rfl

theorem vanished (p : Program) (e : Element) (le : Bool) :
    (p.region.record e (p.current e (update start))).length.getD 0 = 0 := by
  have len := IteratorResizeCallback.length_read
    (IteratorStable.empty_image e le (n:=0) (by decide)) p.region

  have same : (p.region.record e (p.current e (update start))).length =
      (p.region.record e (extent e 0 DataViews.zeros)).length := by
    unfold Region.record extent
    dsimp only
    rw [Nat.zero_mul]
    rfl
  rw [same,len]
  exact Nat.eq_zero_of_le_zero (IteratorLocate.bound p.region (IteratorStable.empty 0))

theorem gone (p : Program) (e : Element) (le : Bool) (k : Nat) :
    (p.input e le).read (update start) k = none :=
  by
    change concrete p.region e le (p.current e (update start)) k = none
    rw [IteratorResizeCallback.concrete,IteratorResizeCallback.live,vanished p e le]
    simp only [Nat.not_lt_zero,decide_false,Bool.false_eq_true,ite_false]

theorem matched {p : Program} (small : p.count ≤ 8) (le : Bool) (e : Element) :
    Matched ((p.backing e).query (p.input e le) (update start) p.window)
      (update start) ((p.input e le).read (update start))
      (TypedArrays.Search.result .includes .undef (fun _ => none) p.window) := by
  let q := (p.backing e).query (p.input e le) (update start) p.window
  let h := update start
  let empty : TypedArrays.Search.Read := fun _ => none
  have stable : TypedArrays.Search.SnapshotOf q h empty := by
    intro j bound
    have inside : p.window.index j < p.count := by
      have lim := ArraySearch.Window.within (show j < p.window.count from bound)
      rw [Program.window,ArraySearch.window_length] at lim
      exact lim
    have limit := Nat.lt_of_lt_of_le inside
      (Nat.le_trans small (show 8 ≤ Arrays.maxLength by decide))
    let z := IteratorStable.empty_image e le (n:=0) (by decide)
    have observed := (IteratorLocate.access p.region z).search h .includes _ limit
    have invalid : concrete p.region e le (extent e 0 DataViews.zeros) (p.window.index j) = none :=
      by
        have off := Nat.not_lt_of_ge (Nat.le_trans
          (IteratorLocate.bound p.region (IteratorStable.empty 0)) (Nat.zero_le (p.window.index j)))
        rw [IteratorResizeCallback.projected z,IteratorResizeCallback.atIndex,ite_eq_right off]
    rw [invalid] at observed
    exact observed
  have result := TypedArrays.Search.matched stable
  refine ⟨?_,result.trace⟩
  intro j found
  have observed := stable j found
  unfold TypedArrays.Search.observe
  rw [gone]
  exact observed

end Single
end JsProof.Test262.TypedRABProbe

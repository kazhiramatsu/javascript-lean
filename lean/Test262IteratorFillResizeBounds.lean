import Test262IteratorFillResizeStore

/-!
ECMA-262 (2025) 23.1.3.7. LengthOfArrayLike on an already invalid
fixed typed array is zero. Otherwise the captured length survives the
conversion of either bound. The conversions execute in source order.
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


def Case.low (c : Case) : V := if c.slot = .first then .object argument else num c.first
def Case.high (c : Case) : V := if c.slot = .stop then .object argument else num c.stop
def Case.request (c : Case) (big : Bool) : ArrayRange.Request :=
  ⟨.fill,.object owner,[c.payload big,c.low,c.high]⟩
def Case.captured (c : Case) (big : Bool) := if c.early big then 0 else c.original
def Case.middle (c : Case) (big : Bool) := if c.slot = .first then update start else c.begin big
def Case.count (c : Case) (big : Bool) := if c.early big then 0 else 1
def Case.plan (c : Case) (big : Bool) : ArrayRange.Plan :=
  .fill owner (if c.early big then 0 else c.first) (c.count big) (c.payload big)

structure Limits (c : Case) : Prop where
  small : c.original ≤ 8
  shrink : c.reduced < c.original
  single : c.stop = c.first+1
  fits : c.stop ≤ c.original
  value : c.value < 21

variable {c : Case} {e : Element} {le : Bool} {pre post : Block}

theorem Limits.first (h : Limits c) : c.first < c.original := by
  change c.first+1 ≤ c.original
  rw [← h.single]
  exact h.fits

theorem length (h : Limits c) (before : Image e le c.source pre)
    (after : Image e le c.result post) (big : Bool) :
    ((fixed c.original).record e (block pre post (c.begin big))).length.getD 0 =
      c.captured big := by
  rw [Case.begin,Case.captured]
  cases c.early big
  · change ((fixed c.original).record e pre).length.getD 0 = c.original
    rw [IteratorResize.measured before,Region.length]
    have fits : (fixed c.original).endPos ≤ c.source.size := by
      change 0 + c.original ≤ c.original
      rw [Nat.zero_add]
      exact Nat.le_refl _
    rw [ite_eq_left fits]
    rfl
  · change ((fixed c.original).record e post).length.getD 0 = 0
    rw [invalid h.shrink after]
    rfl

theorem measured (h : Limits c) (before : Image e le c.source pre)
    (after : Image e le c.result post) (big : Bool) :
    ArrayEdit.measure (ops c e le pre post).edit (c.begin big) owner =
      some (.normal (ArraySearch.truncate (.ofNat (c.captured big))),c.begin big) := by
  have get : (ops c e le pre post).edit.base.get (c.begin big) owner lengthKey =
      some (.normal (num (c.captured big)),c.begin big) := by
    rw [← length h before after big]
    dsimp only [ops]
    rw [ite_eq_left (And.intro rfl rfl)]
  rw [ArrayEdit.measured get]
  rfl

theorem lower (c : Case) (big : Bool) :
    c.edit.convert (c.begin big) c.low =
      some (.normal (ArraySearch.truncate (.ofNat c.first)),c.middle big) := by
  obtain ⟨_,_,slot,_,_,_,_⟩ := c
  cases slot
  · rfl
  · exact IteratorSearch.change _
  · rfl

theorem upper (c : Case) (big : Bool) (n : Nat) (e : Element) (le : Bool) (pre post : Block) :
    ArrayRange.endpoint (ops c e le pre post) (c.middle big) n c.high =
      some (.normal (ArrayEdit.relative n (ArraySearch.truncate (.ofNat c.stop))),c.inStore big) := by
  obtain ⟨x,y,slot,v,a,b,z⟩ := c
  cases slot
  · cases big <;> rfl
  · rfl
  · let d : Case := ⟨x,y,.stop,v,a,b,z⟩
    change (d.edit.convert start (.object argument)).map _ = _
    rw [IteratorSearch.change]
    rfl

theorem bounds (h : Limits c) (big : Bool) :
    let n := c.captured big
    let i := ArrayEdit.relative n (ArraySearch.truncate (.ofNat c.first))
    let j := ArrayEdit.relative n (ArraySearch.truncate (.ofNat c.stop))
    ArrayRange.Plan.fill owner i (j-i) (c.payload big) = c.plan big := by
  have bound : c.original ≤ 2^53 := Nat.le_trans h.small (by decide)
  dsimp only
  rw [ArraySearch.trunc_nat (Nat.le_trans (Nat.le_of_lt h.first) bound),
    ArraySearch.trunc_nat (Nat.le_trans h.fits bound)]
  unfold Case.plan Case.count ArrayEdit.relative Case.captured
  rw [ArraySearch.forward,ArraySearch.forward]
  cases c.early big
  · change ArrayRange.Plan.fill owner (min c.original c.first)
        (min c.original c.stop - min c.original c.first) _ = _
    rw [Nat.min_eq_right (Nat.le_of_lt h.first),Nat.min_eq_right h.fits,h.single,
      Nat.add_sub_cancel_left]
    rfl
  · simp only [ite_true,Nat.min_eq_left (Nat.zero_le _)]

theorem prepared (h : Limits c) (before : Image e le c.source pre)
    (after : Image e le c.result post) (big : Bool) :
    ArrayRange.prepare (ops c e le pre post) (c.begin big) (c.request big) =
      some (.normal (c.plan big),c.inStore big) := by
  have short : c.captured big ≤ ArraySearch.limit := by
    unfold Case.captured
    cases c.early big
    · exact Nat.le_trans h.small (by decide)
    · exact Nat.zero_le _
  rw [ArrayRange.captured (r:=c.request big) (h:=c.begin big) rfl (measured h before after big),
    ArraySearch.length_nat short]
  let build := fun i j => ArrayRange.Plan.fill owner i (j-i) (c.payload big)
  have a : (ops c e le pre post).edit.base.convert (c.begin big) c.low =
      some (.normal (ArraySearch.truncate (.ofNat c.first)),c.middle big) := lower c big
  have f := ArrayRange.start_before_end (make:=build) a
    (upper c big (c.captured big) e le pre post)
  dsimp only [build] at f
  rw [bounds h] at f
  exact f
end JsProof.Test262.IteratorFillResize

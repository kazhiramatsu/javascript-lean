import Test262IteratorFillResizeRead
import ObjectArrayRange

/-!
ECMA-262 (2025) 10.4.5.6 and 10.4.5.18. Perform the conversion in
TypedArraySetElement and inspect the resulting witness. The primitive hook
runs the same valueOf callback as the two bound conversions. A successful
Set on a now out-of-bounds receiver preserves the resized bytes.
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


def layout (c : Case) (e : Element) (le : Bool) : Layout :=
  ⟨owner,(fixed c.original).view e,le⟩

def physical (b : Block) (h : Memory) : TypedArrayWrite.State State :=
  ⟨.live b.size,b.data,h⟩

def primitive (c : Case) (post : Block) : TypedArrayWrite.Primitive State :=
  fun i s => do
    let (.normal (.primitive d),t) ← Conversion.Exotic.run c.edit.methods
      Symbols.Constant.toPrimitive.id s.heap (some .number) (.object i) | none
    return (.normal d,physical post t)

def block (pre post : Block) (h : Memory) := if h.extra.resized then post else pre

def store (c : Case) (e : Element) (le : Bool) (pre post : Block)
    (h : Memory) (id : ObjectId) (k : Key) (v : V) : Option (Outcome State Unit) := do
  guard (id = owner)
  let i ← k.arrayIndex
  let (.normal true,t) ← TypedArrayWrite.setAt (primitive c post) IteratorSearch.inert
    (layout c e le) (physical (block pre post h) h) k (.ofNat i) v (.object owner) | none
  return (.normal (),t.heap)

def ops (c : Case) (e : Element) (le : Bool) (pre post : Block) : ArrayRange.Ops State where
  edit := {
    base := {
      box := fun _ _ => none
      has := fun _ _ _ => none
      get := fun h i k =>
        if i = owner ∧ k = lengthKey then
          some (.normal (num (((fixed c.original).record e (block pre post h)).length.getD 0)),h)
        else none
      convert := c.edit.convert
    }
    allocate := fun _ _ _ => none
    create := fun _ _ _ _ => none
    put := store c e le pre post
    erase := fun _ _ _ => none
  }
  fresh := fun _ _ => none
  rangeError := fun h => (.undef,h)

def Case.early (c : Case) (big : Bool) := decide (c.slot = .value) && big
def Case.during (c : Case) (big : Bool) := decide (c.slot = .value) && !big
def Case.begin (c : Case) (big : Bool) := if c.early big then update start else start
def Case.inStore (c : Case) (big : Bool) := if c.during big then start else update start
def Case.payload (c : Case) (big : Bool) :=
  if c.during big then Objects.Value.object argument else emitted big c.value

variable {c : Case} {e : Element} {le : Bool} {pre post : Block}

theorem scalar_kind (e : Element) :
    TypedArrayWrite.isBig e = (format e).big := by cases e <;> rfl

theorem raw (c : Case) (pre post : Block) :
    TypedArrayWrite.raw (primitive c post) (physical pre start) (.object argument) =
      some (.normal (.number c.edit.value),physical post (update start)) := by
  rw [TypedArrayWrite.raw,primitive]
  dsimp only [physical]
  rw [Conversion.Exotic.run_iff.mpr (IteratorSearch.valueOf c.edit)]
  rfl

theorem cast (c : Case) (e : Element) (le : Bool) (pre post : Block) :
    let big := (format e).big
    ∃ d, TypedArrayWrite.Converted (primitive c post) (layout c e le)
      (physical (block pre post (c.inStore big)) (c.inStore big)) (c.payload big)
      (.normal d,physical post (update start)) := by
  dsimp only
  cases big : (format e).big
  · cases slot : c.slot
    · refine ⟨.number c.edit.value,?_⟩
      rw [Case.inStore,Case.payload,Case.during,slot]
      apply TypedArrayWrite.Converted.scalar (raw c pre post)
      change TypedArrayWrite.scalar (TypedArrayWrite.isBig e) _ = _
      rw [scalar_kind,big]
      rfl
    all_goals
      refine ⟨.number (.ofNat c.value),?_⟩
      rw [Case.inStore,Case.payload,Case.during,slot]
      apply TypedArrayWrite.Converted.scalar rfl
      change TypedArrayWrite.scalar (TypedArrayWrite.isBig e) (.number (.ofNat c.value)) = _
      rw [scalar_kind,big]
      rfl
  · refine ⟨.big (.ofNat c.value),?_⟩
    rw [Case.inStore,Case.payload,Case.during,Bool.not_true,Bool.and_false]
    apply TypedArrayWrite.Converted.scalar rfl
    change TypedArrayWrite.scalar (TypedArrayWrite.isBig e) (.big (.ofNat c.value)) = _
    rw [scalar_kind,big]
    rfl

def Case.source (c : Case) := IteratorStable.empty c.original
def Case.result (c : Case) := c.source.after c.reduced

theorem invalid (small : c.reduced < c.original) (image : Image e le c.result post) :
    ((fixed c.original).record e post).length = none := by
  rw [IteratorResize.measured image,Region.length]
  have lt : ¬ (fixed c.original).endPos ≤ c.result.size := by
    change ¬ 0 + c.original ≤ c.reduced
    rw [Nat.zero_add]
    exact Nat.not_le.mpr small
  rw [ite_eq_right lt]

theorem set (small : c.reduced < c.original) (image : Image e le c.result post)
    (pre : Block) (k : Key) :
    let big := (format e).big
    TypedArrayWrite.SetAt (primitive c post) IteratorSearch.inert (layout c e le)
      (physical (block pre post (c.inStore big)) (c.inStore big)) k (.ofNat c.first)
      (c.payload big) (.object owner) (.normal true,physical post (update start)) := by
  dsimp only
  obtain ⟨_,converted⟩ := cast c e le pre post
  apply TypedArrayWrite.SetAt.same rfl
  apply TypedArrayWrite.after_conversion converted
  intro i hit
  obtain ⟨n,eq,_⟩ := hit.bound
  change ((fixed c.original).record e post).length = some n at eq
  rw [invalid small image] at eq
  cases eq

theorem write (small : c.reduced < c.original) (image : Image e le c.result post)
    (pre : Block) (fits : c.first < Arrays.maxLength) :
    let big := (format e).big
    store c e le pre post (c.inStore big) owner (indexKey c.first) (c.payload big) =
      some (.normal (),update start) := by
  dsimp only
  rw [store]
  rw [Arrays.indexKey_parses fits]
  dsimp only [guard,ite_eq_left (show owner = owner from rfl),bind,Option.bind,pure,Pure.pure]
  rw [TypedArrayWrite.setAt_iff.mpr
    (set small image pre (indexKey c.first))]
  rfl
end JsProof.Test262.IteratorFillResize

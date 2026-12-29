import Test262ArrayShortenExpected
import ObjectArrayRange
import ObjectExoticPrimitive

/-!
Ordinary dense/sparse arrays in a clean realm. Their object IDs are
represented by the live array in Heap.extra and its optional unchanged
array prototype. The conversion object has a single valueOf method.
The method closes over currArray and is called by ToPrimitive with
its own receiver. The copy loop uses the standard ArrayRange machine.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayShorten
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding finish)
open Assign (lengthKey indexKey)
open Arrays (maxLength)
open CountedLoop (value)
open Arrays.Shorten (Row cell seed resize)

abbrev Memory := Heap Row

def initial (s : Fixture) (t : Trial) : Memory :=
  {extra := ⟨s.size,s.size,t.parent s,[]⟩}

def shorter (s : Fixture) (h : Memory) : Memory :=
  {h with extra := resize h.extra.initial h.extra.parent s.short}

def conversion (s : Fixture) : Conversion.Operations Row where
  get := fun h i k =>
    if i = 1 then
      if k = .symbol 0 then some (.normal .undef,h)
      else if k = Conversion.valueOfKey then some (.normal (.object 2),h)
      else none
    else none
  callable := fun _ f => decide (f = .object 2)
  call := fun h f r xs => do
    guard (decide (f = .object 2 ∧ r = .object 1 ∧ xs = []))
    guard (h.extra.edits.isEmpty)
    return (.normal (value s.start),shorter s h)

theorem coerces (s : Fixture) (t : Trial) :
    Conversion.Exotic.FromObject (conversion s) 0 (initial s t) 1 (some .number)
      (.normal (value s.start),shorter s (initial s t)) :=
  Conversion.Exotic.fromObject_iff.mp rfl

def convert (s : Fixture) (h : Memory) (x : V) : Option (Outcome Row ArraySearch.Offset) := do
  let (.normal (.primitive (.number n)),u) ←
    Conversion.Exotic.run (conversion s) 0 h (some .number) x | none
  return (.normal (ArraySearch.truncate n),u)

def base (s : Fixture) : ArraySearch.Ops Row where
  box := fun _ _ => none
  get := fun h i k => do
    guard (i = 0)
    if k = lengthKey then return (.normal (value h.extra.size),h)
    return (.normal (h.extra.read (← k.arrayIndex)),h)
  has := fun h i k => do
    guard (i = 0)
    return (.normal (h.extra.find (← k.arrayIndex)).isSome,h)
  convert := convert s

def edit (s : Fixture) : ArrayEdit.Ops Row where
  base := base s
  allocate := fun _ _ _ => none
  create := fun _ _ _ _ => none
  put := fun h i k v => do
    guard (i = 0)
    return (.normal (),{h with extra := h.extra.put (← k.arrayIndex) v})
  erase := fun h i k => do
    guard (i = 0)
    return (.normal (),{h with extra := h.extra.erase (← k.arrayIndex)})

def ops (s : Fixture) : ArrayRange.Ops Row :=
  ⟨edit s,fun _ _ => none,fun h => (.undef,h)⟩

def request (t : Trial) : ArrayRange.Request :=
  ⟨.copyWithin,.object 0,[value t.target,.object 1]⟩

def plan (s : Fixture) (t : Trial) : ArrayRange.Plan :=
  .copy 0 (.make s.size
    (ArrayEdit.relative s.size (.natural t.target))
    (ArrayEdit.relative s.size (.natural s.start)) s.size)

def Fixture.Valid (s : Fixture) :=
  s.count ≤ maxLength ∧ s.short ≤ s.size ∧ s.start ≤ maxLength

theorem saved {s : Fixture} {t : Trial} (bounds : s.Valid) (target : t.target ≤ maxLength) :
    ArrayRange.prepare (ops s) (initial s t) (request t) =
      some (.normal (plan s t), shorter s (initial s t)) := by
  have fit : s.size ≤ maxLength := Nat.max_le.mpr ⟨by decide,bounds.1⟩
  have measured :
      ArrayEdit.measure (edit s) (initial s t) 0 =
        some (.normal (ArraySearch.truncate (.ofNat s.size)),initial s t) := rfl
  rw [ArrayRange.captured (t:=initial s t) (i:=0) rfl measured,
    ArraySearch.length_nat (Nat.le_trans fit (by decide))]
  change (some (.normal (.copy 0 (.make s.size
      (ArrayEdit.relative s.size (ArraySearch.truncate (.ofNat t.target)))
      (ArrayEdit.relative s.size (ArraySearch.truncate (.ofNat s.start))) s.size)),
      shorter s (initial s t)) : Option (Outcome Row ArrayRange.Plan)) = _
  rw [ArraySearch.trunc_nat (Nat.le_trans target (by decide)),
      ArraySearch.trunc_nat (Nat.le_trans bounds.2.2 (by decide))]
  rfl
end JsProof.Test262.ArrayShorten

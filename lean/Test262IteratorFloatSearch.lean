import Test262IteratorFloatRead

/-!
The search domain is the same tracking receiver. The arbitrary byte
choice affects no length or value consumed by the scan. A match uses
SameValueZero only for includes. The other methods use strict equality.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorFloat
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness Fixed)
open DataViews (Bytes zeros Span Stores Update Encoding Admits)
open TypedArrayResize (format)
open TypedArrayWrite (Layout ElementWrite)
open IteratorResize (owner)
open ArraySearch (Method Query Request Trail Visits Searches)
open KeyedTable.Read (take datum Reader number)
open Assign (lengthKey indexKey)

def initial : Heap Unit := ⟨[],()⟩

def Program.contents (p : Program) := fill p.size blank p.writes

def Program.get (p : Program) (h : Heap Unit) (i : ObjectId) (k : Key) : Option (Outcome Unit V) := do
  guard (i = owner)
  if k = lengthKey then return (.normal (num p.size),h)
  let j ← k.arrayIndex
  return (.normal (if j < p.size then item (p.contents j) else .undef),h)

def Program.has (p : Program) (h : Heap Unit) (i : ObjectId) (k : Key) : Option (Outcome Unit Bool) := do
  guard (i = owner)
  let j ← k.arrayIndex
  return (.normal (decide (j < p.size)),h)

def Program.ops (p : Program) : ArraySearch.Ops Unit where
  box _ _ := none
  get := p.get
  has := p.has
  convert h v := match v with
    | .primitive (.number n) => some (.normal (ArraySearch.truncate n),h)
    | _ => none

def Assertion.request (a : Assertion) : Request := ⟨a.method,.object owner,item a.needle,none⟩

def Program.query (p : Program) (a : Assertion) : Query Unit :=
  ArraySearch.requestQuery p.ops a.request owner p.size none

def physical (p : Program) (e : Element) (le : Bool) (h : Bytes) (k : Nat) :=
  some ((state p.size e le h).value k)

variable {p : Program} {j : Nat} {e : Element} {le : Bool} {h : Bytes}

theorem measured (p : Program) (e : Element) (le : Bool) (h : Bytes) :
    p.ops.get initial owner lengthKey =
      some (.normal (num ((state p.size e le h).record.length.getD 0)),initial) := by
  rw [length];rfl

theorem prepared (small : p.size ≤ 8) (a : Assertion) :
    ArraySearch.prepare p.ops initial a.request = some (.normal (p.query a),initial) := by
  rw [ArraySearch.captured (i:=owner) (u:=initial) (v:=initial) (t:=initial)
    (raw:=num p.size) (len:=ArraySearch.truncate (.ofNat p.size)) rfl rfl rfl,
    ArraySearch.length_nat (Nat.le_trans small (by decide)),Program.query]
  cases p.size <;> rfl

theorem present (small : p.size ≤ 8) (inside : j < p.size) :
    p.ops.has initial owner (indexKey j) = some (.normal true,initial) ∧
    p.ops.get initial owner (indexKey j) = some (.normal (item (p.contents j)),initial) := by
  have bound : j < Arrays.maxLength := Nat.lt_of_lt_of_le inside (Nat.le_trans small (by decide))
  constructor
  · change p.has _ _ _ = _
    rw [Program.has,Arrays.indexKey_parses bound]
    refine repack (x:=()) rfl (repack (x:=j) rfl ?_)
    rw [decide_eq_true inside]
    rfl
  · change p.get _ _ _ = _
    rw [Program.get,Arrays.indexKey_parses bound]
    refine repack (x:=()) rfl ?_
    rw [ite_eq_right (Arrays.indexKey_not_length bound)]
    refine repack (x:=j) rfl ?_
    rw [ite_eq_left inside]
    rfl

theorem descriptor (image : Image p.size e le p.contents h)
    (small : p.size ≤ 8) (inside : j < p.size) :
    (state p.size e le h).descriptor (.ofNat j) = some (.fresh (item (p.contents j))) := by
  refine TypedArrayIndex.descriptor_iff.mpr ⟨j,?_,?_⟩
  · have bound : j ≤ 2^53 := Nat.le_trans (Nat.le_of_lt inside) (Nat.le_trans small (by decide))
    exact (valid bound).mpr ⟨rfl,inside⟩
  · rw [concrete image inside]

theorem captured (p : Program) (a : Assertion) :
    (p.query a).window.length = p.size := ArraySearch.window_length ..

theorem snapshot (image : Image p.size e le p.contents h) (small : p.size ≤ 8)
    (a : Assertion) : ArraySearch.Snapshot (p.query a) initial (physical p e le h) := by
  intro i live
  have inRange := ArraySearch.Window.within live
  rw [captured] at inRange
  obtain ⟨has,get⟩ := present small inRange
  rw [physical,concrete image inRange]
  change ArraySearch.probe p.ops a.method initial owner _ = _
  by_cases direct : a.method = .includes
  · rw [direct,ArraySearch.includes_get,ArraySearch.read,get];rfl
  · rw [ArraySearch.present direct has,ArraySearch.read,get];rfl
end JsProof.Test262.IteratorFloat

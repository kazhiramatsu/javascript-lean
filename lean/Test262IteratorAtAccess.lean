import Test262IteratorAtRead

/-!
Array.prototype.at on a byte-backed receiver. Length uses the
current view. The position is relative to that snapshot. The final
Get is a fresh byte observation at the current capacity.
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

structure Context where
  region : Region
  kind : Element
  little : Bool
  before : Block
  after : Block
  edit : Edit

def Context.block (a : Context) (h : Memory) := if h.extra.resized then a.after else a.before

def Context.size (a : Context) (h : Memory) :=
  (a.region.record a.kind (a.block h)).length.getD 0

def Context.load (a : Context) (h : Memory) (k : Nat) :=
  (concrete a.region a.kind a.little (a.block h) k).getD .undef

def Context.get (a : Context) (h : Memory) (i : ObjectId) (key : Key) :
    Option (Outcome State V) := do
  guard (i = owner)
  if key = lengthKey then return (.normal (ArrayFrom.index (a.size h)),h)
  let k ← key.arrayIndex
  return (.normal (a.load h k),h)

def Context.ops (a : Context) : ArraySearch.Ops State where
  box _ _ := none
  has _ _ _ := none
  convert := a.edit.convert
  get := a.get

def Context.result (a : Context) (t : Memory) (n : Nat) (x : Number) : V :=
  match ArrayRange.index n (ArraySearch.truncate x) with
  | none => .undef
  | some k => a.load t k

def Context.Executed (a : Context) (argument : V) (t : Memory) (value : V) :=
  ArrayRange.At.Reached a.ops start (.object owner) argument (.normal value,t)

variable {a : Context} {k n : Nat} {x : Number} {t : Memory} {arg : V}

theorem read_key (small : k < Arrays.maxLength) :
    a.ops.get t owner (indexKey k) = some (.normal (a.load t k),t) := by
  change a.get t owner (indexKey k) = _
  rw [Context.get,Arrays.indexKey_parses small]
  refine repack (x:=()) rfl ?_
  rw [ite_eq_right (Arrays.indexKey_not_length small)]
  rfl

theorem rechecked (len : a.size start = n) (bound : n ≤ 8)
    (converted : a.edit.convert start arg = some (.normal (ArraySearch.truncate x),t)) :
    a.Executed arg t (a.result t n x) := by
  have get : a.ops.get start owner lengthKey = some (.normal (ArrayFrom.index n),start) := by
    rw [← len];rfl
  have pos : a.ops.convert start arg = some (.normal (ArraySearch.truncate x),t) := converted
  have toInt : a.ops.convert start (ArrayFrom.index n) =
      some (.normal (ArraySearch.truncate (.ofNat n)),start) := rfl
  apply ArrayRange.At.run_iff.mp
  rw [ArrayRange.At.converted (i:=owner) rfl get toInt pos,
    ArraySearch.length_nat (Nat.le_trans bound (by decide))]
  unfold ArrayRange.At.lookup Context.result
  cases hit : ArrayRange.index n (ArraySearch.truncate x) with
  | none => rfl
  | some k =>
    have small := Nat.lt_of_lt_of_le (ArrayRange.index_lt hit)
      (Nat.le_trans bound (by decide : 8 ≤ Arrays.maxLength))
    exact read_key small

theorem missing {b : Block} {e : Element} {le : Bool} {r : Region}
    (gone : (r.record e b).length.getD 0 ≤ k) :
    (concrete r e le b k).getD .undef = .undef := by
  rw [IteratorResizeCallback.concrete,IteratorResizeCallback.live,decide_eq_false (Nat.not_lt_of_ge gone)]
  rfl
end JsProof.Test262.IteratorAt

import Test262TypedJoinFormatText
import ObjectArrayCallback

/-!
ECMA-262 (2025) §23.1.3.21. The ordinary array controls callback
count and order. The callback ignores its first argument, reads its
typed receiver at the supplied index, and converts that Number.
The output log describes the freshly allocated dense result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedJoinFormat
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take number Reader)
open TypedJoin (Separator argument convert initial)
open TypedCallback.Read (binding)
open Assignments (ascii)
open TypedWindow (Memory Event)
open ArrayJoin (item)
open TypedArrayIndex (Snapshot)
open TypedJoin (strings codec)

namespace Mapping
open ArrayJoin.Dense (array indexed property)
open ArrayCallback (Loop Trail Tick Progress Invocation indexValue Visits)

abbrev State := Nat × List Text
def live (i : Nat) (acc : List Text) : Heap State := ⟨[],i,acc⟩
def sourceId := 10
def fn := 11
def rawValue (x : Datum) : V := .primitive x
def args (i : Nat) (x : V) : Invocation :=
  ⟨.object fn,.undef,[x,indexValue i,.object sourceId]⟩

def base (xs : Column) : ArraySearch.Ops State :=
  { ArrayJoin.Dense.base (array rawValue xs) sourceId with
    has h _ k := some (.normal ((array rawValue xs).own k).isSome,h) }

def call (a : Snapshot) (r : Format) (h : Heap State) (req : Invocation) :
    Option (Outcome State V) := do
  let [_,i,_] := req.args | none
  guard (i = indexValue h.extra.1)
  let (.normal (.primitive (.number n)),t) ← (TypedJoin.base a).get h a.record.id
    (Assign.indexKey h.extra.1) | none
  return (.normal (asText (r.format n)),t)

def put (h : Heap State) (id i : Nat) (v : V) : Option (Outcome State Unit) := do
  let .primitive (.text s) := v | none
  guard (id = arrayId ∧ i = h.extra.1)
  return (.normal (),live (i+1) (s::h.extra.2))

def ops (xs : Column) (a : Snapshot) (r : Format) : ArrayCallback.Ops State where
  base := base xs
  callable _ v := decide (v = .object fn)
  invoke := call a r
  allocate h id n := if id = sourceId ∧ n = xs.length then some (.normal arrayId,h) else none
  create := put

def request : ArrayCallback.Request := ⟨.map,.object sourceId,.object fn,none⟩
def loop (xs : Column) (a : Snapshot) (r : Format) : Loop State :=
  ⟨ops xs a r,request,sourceId,xs.length,some arrayId⟩

def event (i : Nat) (x : Datum) : ArrayCallback.Event :=
  ⟨i,.normal (some (rawValue x)),some (args i (rawValue x))⟩

variable {xs : Column} {a : Snapshot} {r : Format} {k : Nat} {x : Datum}
  {n : Number} {acc : List Text}

theorem prepared (small : xs.length ≤ 10) (a : Snapshot) (r : Format) :
    ArrayCallback.prepare (ops xs a r) (live 0 []) request =
      some (.normal (loop xs a r),live 0 []) := by
  have found : (ops xs a r).base.get (live 0 []) sourceId Assign.lengthKey =
      some (.normal (indexValue xs.length),live 0 []) := rfl
  have cast : (ops xs a r).base.convert (live 0 []) (indexValue xs.length) =
      some (.normal (ArraySearch.truncate (.ofNat xs.length)),live 0 []) := rfl
  rw [ArrayCallback.captured (i:=sourceId) rfl found cast,
    ArraySearch.length_nat (Nat.le_trans small (by decide))]
  exact ArrayCallback.species (count:=xs.length) rfl rfl (ite_eq_left ⟨rfl,rfl⟩)

theorem present (small : xs.length ≤ 10) (a : Snapshot) (r : Format) (h : Heap State)
    (hit : item xs k = some x) : (loop xs a r).probe h k = some (.normal (some (rawValue x)),h) := by
  have bound := Nat.le_trans small (show 10 ≤ Arrays.maxLength by decide)
  have own := property rawValue bound hit
  have got : (base xs).get h sourceId (Assign.indexKey k) = some (.normal (rawValue x),h) :=
    indexed rawValue bound hit sourceId h
  have found : (base xs).has h sourceId (Assign.indexKey k) = some (.normal true,h) := by
    change some (Objects.Completion.normal ((array rawValue xs).own _).isSome,h) = _
    rw [own];rfl
  change ArraySearch.probe (base xs) .indexOf h sourceId k = _
  rw [ArraySearch.probe]
  dsimp only
  rw [found]
  change ArraySearch.read (base xs) h sourceId (Assign.indexKey k) = _
  rw [ArraySearch.read,got];rfl
  intro bad;cases bad

end Mapping
end JsProof.Test262.TypedJoinFormat

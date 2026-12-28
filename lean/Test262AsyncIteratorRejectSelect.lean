import Test262AsyncIteratorRejectProbe

/-!
Abrupt paths preserve the distinction between a getter, numeric
conversion, invalid length, Get of the first element after allocating
the output, and rejection of a generator's next promise. The generator
prototype supplies its own iterator identity method. The slot model
only admits a generator with a single throwing statement.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorReject
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take text word datum Reader)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assign (lengthKey indexKey)
open IteratorObjects (iteratorKey)
open IteratorCells (State Memory)
open IteratorCells.Id (root source iterProto arrayProto stringProto arrayIter stringIter)
open IteratorCells (plain)
open IteratorCells.Id (root source iterProto arrayProto stringProto arrayIter stringIter)
open IteratorCells (plain)
open Assertion (Constructor Placement Case)
open KeyedTable.Read (Atom)

set_option exponentiation.threshold 4096

def firstIndex (h : Memory) (n : Nat) : Option Origin := do
  guard (0 < n)
  let (.normal _,t) ← IteratorCells.arrayTarget h (some n) | none
  let (.throwValue e,u) ← lookup t (indexKey 0) | none
  throwing u (indexKey 0) e

def arrayLike (h : Memory) (fallback : Bool) : Option Origin := do
  let (length,t) ← lookup h lengthKey
  match length with
  | .throwValue e => throwing t lengthKey e
  | .typeError => none
  | .normal size =>
    match ← convert size with
    | .typeError => return .conversion
    | .normal n =>
      if fallback then
        guard (Arrays.maxLength < n)
        return .overflow
      firstIndex t n
    | _ => none

def generatorMethod := IteratorCells.Id.mapFn

def begin (h : Memory) (isAsync : Bool) (fn : Nat) : Option Origin := do
  guard (fn = generatorMethod)
  let result : V := .object source
  let .object i := result | none
  let (.normal (.object next),t) ←
    Objects.get calls h i nextKey result h.nodes.length | none
  guard (next = IteratorCells.Id.next)
  let (.normal _,_) ← IteratorCells.arrayTarget t none | none
  return .generator isAsync

def syncProbe (h : Memory) (fallback : Bool) : Option Origin := do
  match ← method h .iterator with
  | .absent => arrayLike h fallback
  | .failed site => return site
  | .found fn => begin h false fn

def select (h : Memory) (fallback : Bool) : Option Origin := do
  match ← method h .asyncIterator with
  | .absent => syncProbe h fallback
  | .failed site => return site
  | .found fn => begin h true fn

def generatorRealm (isAsync : Bool) : Memory :=
  let site := if isAsync then Site.asyncIterator else Site.iterator
  let obj := plain.put site.property (.data (.object generatorMethod) true false true)
  let proto := obj.put nextKey (.data (.object IteratorCells.Id.next) true false true)
  IteratorCells.realm {prototype:=some IteratorCells.Id.control} proto plain plain plain {}

def Subject.locate : Subject → Option Origin
  | .invalidMapper f => validate (realm (Arrays.build (some arrayProto) 0 [])) f.value
  | .nullish missing => noInput (if missing then .undef else .primitive .null)
  | .getter site => select (realm (plain.put site.property AsyncIteratorReject.getter)) false
  | .badMethod site v => select (realm (plain.put site.property (.fresh v.value))) false
  | .bigint n =>
    let o := plain.put lengthKey (.fresh (.primitive (.big n)))
    select (realm (o.put (indexKey 0) (.fresh (ArrayFrom.index 0)))) false
  | .large n =>
    select (realm (plain.put lengthKey (.fresh (ArrayFrom.index n)))) true
  | .element =>
    let o := plain.put lengthKey (.fresh (ArrayFrom.index 1))
    select (realm (o.put (indexKey 0) AsyncIteratorReject.getter)) false
  | .generator isAsync => select (generatorRealm isAsync) false

theorem first_failure {h site} (bad : method h .asyncIterator = some (.failed site))
    (fallback : Bool) : select h fallback = some site := by
  rw [select,bad];rfl

theorem sync_failure {h site} (noneFirst : method h .asyncIterator = some .absent)
    (bad : method h .iterator = some (.failed site)) (fallback : Bool) :
    select h fallback = some site := by
  rw [select,noneFirst]
  change syncProbe h fallback = _
  rw [syncProbe,bad];rfl

theorem needs_both {h} (first : method h .asyncIterator = some .absent)
    (second : method h .iterator = some .absent) (fallback : Bool) :
    select h fallback = arrayLike h fallback := by
  rw [select,first]
  change syncProbe h fallback = _
  rw [syncProbe,second];rfl

theorem big_length (n : Int) : (Subject.bigint n).locate = some .conversion := rfl

theorem length_bound {n} (large : Arrays.maxLength < n) (small : n ≤ ArraySearch.limit) :
    (Subject.large n).locate = some .overflow := by
  let h := realm (plain.put lengthKey (.fresh (ArrayFrom.index n)))
  change select h true = _
  rw [needs_both (h:=h) rfl rfl, arrayLike]
  have looked : lookup h lengthKey = some (.normal (ArrayFrom.index n),h) := rfl
  rw [looked]
  dsimp only [Bind.bind, Option.bind]
  rw [natural_length small]
  dsimp only
  rw [guard,ite_eq_left large];rfl

theorem getter_failure (site : Site) : (Subject.getter site).locate =
    some (.read site.property) := by cases site <;> rfl

theorem first_getter : Subject.element.locate = some (.read (indexKey 0)) := rfl

theorem generator_failure (isAsync : Bool) :
    (Subject.generator isAsync).locate = some (.generator isAsync) := by cases isAsync <;> rfl
end JsProof.Test262.AsyncIteratorReject

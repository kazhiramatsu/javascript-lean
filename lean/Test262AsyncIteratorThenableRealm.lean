import Test262AsyncIteratorThenableGenerator

/-!
Ordinary source and target properties share one heap. An array-like
source captures length one. A values() iterator instead re-reads
the array via its inherited next method. The third route captures
the original continuation of a synchronous generator.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorThenable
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
open Assignment.Closing (returnKey)
open AsyncIteratorReject (Parts)
open AsyncIteratorReject.Assertion (Constructor Placement Case allocate waitOn)
open AsyncFromSync (Payload)
open AsyncIteratorReject.Assertion (attach)

inductive Route where
  | element (id : Nat)
  | iterator (id fn : Nat)
  | generated (state : GeneratorControl.State)

structure Active where
  request : Request
  heap : Memory
  target : Nat
  route : Route

def Source.behavior : Source → Option Body
  | .plainZero => none
  | .sized body | .values body => some body
  | .cleanup => some .rejectUndefined

def thenable := plain.put thenKey (.fresh (.object thenMethod))

def sized (v : V) :=
  let s := plain.put lengthKey (.fresh (ArrayFrom.index 1))
  s.put (indexKey 0) (.fresh v)

def realm (o : Object) := ((AsyncIteratorCopy.realm o {}).heap.setNode actor thenable)

def input (s : Source) : Option (V × Memory) := do
  match s with
  | .plainZero => return (.object source,(AsyncIteratorCopy.realm (sized (ArrayFrom.index 0)) {}).heap)
  | .sized _ => return (.object source,realm (sized (.object actor)))
  | .values _ =>
    let o ← Arrays.literal (some arrayProto) [some (.object actor)]
    let h := realm o
    let .object fn ← Indexed.read h source iteratorKey | none
    guard (fn = IteratorCells.Id.arrayIter)
    let (.normal v,t) := IteratorCells.invoke fn (.object source) [] h | none
    return (v,t)
  | .cleanup => none

def select (r : Request) : Option Active := do
  let (v,h) ← input r.source
  let (way,t) ← AsyncIteratorCopy.route v h
  let (.normal i,u) ← IteratorCells.arrayTarget t way.size | none
  match way with
  | .indexed j 1 => return ⟨r,u,i,.element j⟩
  | .sync it fn => return ⟨r,u,i,.iterator it fn⟩
  | _ => none

def generator : Option Active := do
  let base := plain.put iteratorKey (.data (.object AsyncIteratorReject.generatorMethod) true false true)
  let base := base.put nextKey (.data (.object IteratorCells.Id.next) true false true)
  let base := base.put returnKey (.data (.object returnMethod) true false true)
  let world := IteratorCells.realm {prototype:=some IteratorCells.Id.repeated}
    thenable plain plain base {}
  let .absent ← AsyncIteratorReject.method world .asyncIterator | none
  let .found fn ← AsyncIteratorReject.method world .iterator | none
  guard (fn = AsyncIteratorReject.generatorMethod)
  let some (.object next) := Indexed.read world source nextKey | none
  guard (next = IteratorCells.Id.next)
  let (.normal i,t) ← IteratorCells.arrayTarget world none | none
  return ⟨⟨.cleanup,.absent,false⟩,t,i,.generated (Producer.initial t)⟩

def setup (r : Request) : Option Active := do
  match r.source with
  | .cleanup =>
    let .absent := r.mapper | none
    guard (!r.count)
    generator
  | _ => select r

def syncValue (h : Memory) (id : Nat) : Option V := do
  let .primitive (.flag false) ← Indexed.read h id doneKey | none
  Indexed.read h id valueKey

def first (a : Active) : Option (V × Active) := do
  match a.route with
  | .element i => return (← Indexed.read a.heap i (indexKey 0),a)
  | .iterator it fn =>
    let (.normal (.object j),t) := IteratorCells.invoke fn (.object it) [] a.heap | none
    return (← syncValue t j,{a with heap:=t})
  | .generated s =>
    let .start := s.status | none
    let (id,u) ← Producer.yielded a.heap
    let h := {a.heap with nodes:=u.memory.heap.nodes}
    return (← syncValue h id,{a with heap:=h,route:=.generated u})

theorem read_value {h id v} (ok : syncValue h id = some v) (call : Calls State) :
    Get call h id doneKey (.object id) h.nodes.length (.normal (flag false),h) ∧
    Get call h id valueKey (.object id) h.nodes.length (.normal v,h) := by
  obtain ⟨d,done,rest⟩ := unpack ok
  cases d with
  | primitive x =>
    cases x with
    | flag b =>
      cases b with
      | false => exact ⟨Indexed.get_data done call,Indexed.get_data rest call⟩
      | true => cases rest
    | _ => cases rest
  | _ => cases rest

theorem captured {a : Active} {r : Request} (ok : select r = some a) :
    ∃ v h path t, input r.source = some (v,h) ∧ AsyncIteratorCopy.route v h = some (path,t) ∧
      IteratorCells.arrayTarget t path.size = some (.normal a.target,a.heap) ∧
      t.node a.target = none := by
  obtain ⟨⟨v,h⟩,made,ok⟩ := unpack ok
  obtain ⟨⟨path,t⟩,routed,ok⟩ := unpack ok
  obtain ⟨⟨out,u⟩,allocated,ok⟩ := unpack ok
  cases out with
  | normal i =>
    refine ⟨v,h,path,t,made,routed,?_⟩
    obtain ⟨_,fresh,_⟩ := IteratorCells.array_created allocated
    dsimp only at ok
    split at ok <;> cases ok <;> exact ⟨allocated,fresh⟩
  | _ => cases ok
end JsProof.Test262.AsyncIteratorThenable

import Test262AsyncIteratorMapLoop

/-!
The outer source, captured iterator, inner array and target occupy
different slots. The generator path looks up the intrinsic symbols and
captures next before any array is constructed. Lexically fixed, inert
literals have reserved slots. The yield* iterator itself is acquired
only on the first next.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorMap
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
open AsyncIteratorReject.Assertion (allocate waitOn)
open AsyncFromSync (Payload)
open AsyncIteratorReject.Assertion (attach establish)
open AsyncIteratorCopy (Item request asyncKey Cell Entries)

def caller := IteratorCells.Id.control
def record := IteratorCells.Id.expected
def prom := IteratorCells.Id.global
def proto := IteratorCells.Id.repeated
def create := IteratorCells.Id.mapFn
def next := IteratorCells.Id.next

inductive Generator where
  | loop (g : Loop)
  | delegate
  | active (i fn : Nat)
  | wrapped (index : Nat)

def Generator.isAsync : Generator → Bool
  | .loop g => g.isAsync
  | _ => true

def Generator.receiver : Generator → Nat
  | .delegate | .active .. => record
  | _ => caller

def Generator.key (g : Generator) := if g.isAsync then asyncKey else iteratorKey

def Generator.home (g : Generator) (inner : Object) : Memory :=
  let method := plain.put g.key (.fresh (.object create))
  let identity := plain.put g.key (.data (.object create) true false true)
  let parents := identity.put nextKey (.data (.object next) true false true)
  let iteratorObject : Object := match g with
    | .wrapped _ => plain.put nextKey (.fresh (.object next))
    | _ => {prototype:=some proto}
  IteratorCells.realm inner method iteratorObject plain parents {}

def getCreator (h : Memory) (i : Nat) : Option (Bool × Nat) := do
  match ← Indexed.read h i asyncKey with
  | .object fn => return (true,fn)
  | .primitive .undef =>
    let .object fn ← Indexed.read h i iteratorKey | none
    return (false,fn)
  | _ => none

def acquire (g : Generator) (h : Memory) : Option Nat := do
  let (a,fn) ← getCreator h g.receiver
  guard (decide (a = g.isAsync ∧ fn = create))
  let .object f ← Indexed.read h record nextKey | none
  guard (decide (f = next))
  return f

inductive Way where
  | indexed (i n : Nat) (promises : List (Nat × Nat))
  | iterable (fn : Nat) (body : Generator)

structure Ready where
  heap : Memory
  target : Nat
  way : Way

def initial (g : Generator) (inner : Object) : Option Ready := do
  let h := g.home inner
  let fn ← acquire g h
  let (.normal i,t) ← IteratorCells.arrayTarget h none | none
  return ⟨t,i,.iterable fn g⟩

def Input.prepare : Input → Option Ready
  | .sized n xs => do
    let st ← (AsyncIteratorCopy.Input.plain (some n) xs false).start
    let .indexed i len := st.route | none
    return ⟨st.heap,st.target,.indexed i len st.promises⟩
  | .delegated xs => do
    let arr ← Arrays.literal (some arrayProto) (xs.map fun n => some (ArrayFrom.index n))
    initial .delegate arr
  | .generator a n m => initial (.loop ⟨a,n,m,.initial⟩) plain
  | .wrapped => initial (.wrapped 0) plain

theorem async_first {h : Memory} {i fn}
    (hit : Indexed.read h i asyncKey = some (.object fn)) : getCreator h i = some (true,fn) := by
  unfold getCreator;rw [hit];rfl

theorem captured (g : Generator) (inner : Object) :
    acquire g (g.home inner) = some next := by
  cases g with
  | loop s => cases s with | mk a _ _ _ => cases a <;> rfl
  | _ => rfl

theorem target {g o t} (ok : initial g o = some t) :
    t.way = .iterable next g ∧ (g.home o).node t.target = none ∧
      ∃ arr, Arrays.Constructs (some arrayProto) [] (some arr) ∧
        t.heap.node t.target = some arr := by
  obtain ⟨fn,got,ok⟩ := unpack ok
  obtain ⟨⟨out,u⟩,made,rest⟩ := unpack ok
  cases out with
  | normal i =>
    cases rest
    rw [captured] at got
    cases got
    obtain ⟨built,fresh,found,_⟩ := IteratorCells.array_created made
    exact ⟨rfl,fresh,_,built,found⟩
  | _ => cases rest
end JsProof.Test262.AsyncIteratorMap

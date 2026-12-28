import Test262AsyncIteratorConstructDescriptors

/-!
Method lookup or LengthOfArrayLike precedes construction. A named
iterator has a mutable, ordinary i property. Its next method receives
the actual iterator and no arguments. The observable return method
is present on both kinds of named sources.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorConstruct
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
open AsyncIteratorReject.Assertion (Constructor Case allocate waitOn)
open AsyncFromSync (Payload)
open AsyncIteratorReject.Assertion (attach establish)
open AsyncIteratorCopy (Item request asyncKey Cell Entries Route)

open AsyncIteratorClose (method self nextMethod returning)

inductive Path where
  | ordinary (route : Route) (promises : List (Nat × Nat))
  | named (isAsync : Bool) (limit : Nat)

def Path.size : Path → Option Nat
  | .ordinary r _ => r.size
  | .named .. => none

structure Active where
  builder : Builder
  path : Path
  target : Nat
  heap : Memory
  calls : Log
  returned : Bool := false
  exhausted : Bool := false

def iKey := key "i"

def mutable (b : Bool) : Option Memory := do
  let h := AsyncIteratorClose.realm b
  let o ← h.node source
  return h.setNode source (o.put iKey (.fresh (ArrayFrom.index 0)))

def named (b : Bool) : Option Memory := do
  let h ← mutable b
  let a ← method h
  guard (a = b)
  let .object id ← self (.object source) [] | none
  let .object fn ← Indexed.read h id nextKey | none
  guard (id = source ∧ fn = nextMethod)
  return h

def prepare (b : Builder) (input : AsyncIteratorCopy.Input) : Option (Path × Memory) := do
  let (x,s) ← input.evaluate
  let h ← b.bind s.heap
  let (way,t) ← AsyncIteratorCopy.route x h
  return (.ordinary way s.promises,t)

def acquire (b : Builder) : Input → Option (Path × Memory)
  | .array xs => prepare b (.array (xs.map Cell.scalar) false)
  | .sized n xs => prepare b (.plain (some n) xs false)
  | .custom async n => do
    let .intrinsic := b | none
    return (.named async n,← named async)

def setup (b : Builder) (x : Input) (before : Log) : Option Active := do
  let (way,h) ← acquire b x
  let target ← b.build h way.size before
  return ⟨b,way,target.id,target.heap,target.calls,false,false⟩

theorem live_return (b : Bool) :
    ∃ h, named b = some h ∧ Indexed.read h source returnKey = some (.object returning) ∧
      Indexed.read h source iKey = some (ArrayFrom.index 0) := by
  cases b <;> exact ⟨_,rfl,rfl,rfl⟩

theorem after_acquisition {b x calls s} (ok : setup b x calls = some s) :
    ∃ h, acquire b x = some (s.path,h) ∧
      b.build h s.path.size calls = some ⟨s.heap,s.target,s.calls⟩ ∧
      s.builder = b ∧ s.returned = false ∧ s.exhausted = false := by
  obtain ⟨⟨way,h⟩,path,ok⟩ := unpack ok
  obtain ⟨⟨t,i,log⟩,built,ok⟩ := unpack ok
  cases ok
  exact ⟨_,path,built,rfl,rfl,rfl⟩

def bump (h : Memory) (k : Nat) : Option Memory := do
  let (.normal _,t) ← strictSet IteratorCells.invoke h source iKey (ArrayFrom.index (k+1))
    (.object source) h.nodes.length | none
  return t

def advance (h : Memory) (k n : Nat) : Option (Nat × Memory) := do
  let current ← Indexed.read h source iKey
  guard (decide (current = ArrayFrom.index k ∧ k ≤ 8 ∧ n ≤ 8))
  if k < n then
    return IteratorResult.create (← bump h k) root current false
  return IteratorResult.create h root .undef true

theorem yields {h k n id t} (ok : advance h k n = some (id,t)) :
    Indexed.read h source iKey = some (ArrayFrom.index k) ∧ k ≤ 8 ∧ n ≤ 8 ∧
    ((k < n ∧ ∃ u, bump h k = some u ∧
       IteratorResult.create u root (ArrayFrom.index k) false = (id,t)) ∨
      (n ≤ k ∧ IteratorResult.create h root .undef true = (id,t))) := by
  obtain ⟨current,got,ok⟩ := unpack ok
  obtain ⟨_,test,ok⟩ := unpack ok
  obtain ⟨eq,small,bound⟩ := of_decide_eq_true (guarded test)
  subst current
  refine ⟨got,small,bound,?_⟩
  split at ok
  · next more =>
    obtain ⟨u,updated,eq⟩ := unpack ok
    exact .inl ⟨more,u,updated,Option.some.inj eq⟩
  · next done => exact .inr ⟨Nat.le_of_not_gt done,Option.some.inj ok⟩

theorem bumped {h i t} (ok : bump h i = some t) :
    Set IteratorCells.invoke h source iKey (ArrayFrom.index (i+1)) (.object source)
      h.nodes.length (.normal true,t) := by
  obtain ⟨⟨out,u⟩,written,rest⟩ := unpack ok
  obtain ⟨⟨r,z⟩,put,eq⟩ := Assign.map_some written
  cases r with
  | normal b =>
    cases b <;> cases eq <;> cases rest
    exact set_iff.mpr put
  | _ => cases eq;cases rest
end JsProof.Test262.AsyncIteratorConstruct

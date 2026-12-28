import Test262AsyncIteratorObserveLength

/-!
GetMethod precedence is independent of whether the function that
is installed happens to be an ordinary or an async generator. The
array-like length is captured only on two missing methods.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorObserve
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
open AsyncIteratorCopy (Item Cell Entries request asyncKey)
open AsyncFromSync (Payload)
open AsyncIteratorMap (Loop Cursor)
open IteratorCells.Id (mapFn control next)
open Assignments (ascii)

def Subject.initial : Subject → AsyncIteratorCopy.InputState
  | .ordinary _ ps => ⟨AsyncIteratorObserve.ordinary ps,[]⟩
  | .bag _ n xs => AsyncIteratorObserve.bag n xs

def Subject.label : Subject → Text
  | .ordinary _ _ => []
  | .bag label .. => label

def read (s : Subject) (h : Memory) (k : Key) : Option (V × Memory) := do
  let op := match s with
    | .ordinary _ ps => ordinaryRead ps h k (.object source)
    | .bag label .. => trapRead label h k
  let (.normal v,t) ← op | none
  return (v,t)

def method (s : Subject) (h : Memory) (k : Key) : Option (Option ObjectId × Memory) := do
  let (v,t) ← read s h k
  match v with
  | .primitive .undef | .primitive .null => return (none,t)
  | .object fn =>
    guard (fn = mapFn)
    return (some fn,t)
  | _ => none

inductive Route where
  | iterating (viaAsync : Bool) (g : Producer) (iterator fn : ObjectId) (cursor : Cursor)
  | indexed (length : Nat)

def Route.size : Route → Option Nat
  | .iterating .. => none
  | .indexed n => some n

def capture (s : Subject) (a : Bool) (h : Memory) (fn : ObjectId) : Option (Route × Memory) := do
  let .ordinary (some g) _ := s | none
  guard (fn = mapFn)
  guard (a || !g.isAsync)
  guard (!a || g.isAsync || !g.promised)
  let .object m ← Indexed.read h generatorId nextKey | none
  guard (m = next)
  return (.iterating a g generatorId m .initial,h)

def indexed (s : Subject) (h : Memory) : Option (Route × Memory) := do
  let (v,t) ← read s h lengthKey
  let (n,u) ← toLength s.label t v
  guard (n ≤ 8)
  return (.indexed n,u)

def select (s : Subject) (h : Memory) : Option (Route × Memory) := do
  let (async,t) ← method s h asyncKey
  if let some fn := async then return ← capture s true t fn
  let (sync,u) ← method s t iteratorKey
  if let some fn := sync then return ← capture s false u fn
  indexed s u

theorem missing {s h k z} :
    method s h k = some (none,z) ↔
      read s h k = some (.undef,z) ∨ read s h k = some (.primitive .null,z) := by
  constructor
  · intro hit
    obtain ⟨⟨x,u⟩,got,hit⟩ := unpack hit
    cases x with
    | primitive d =>
      cases d with
      | undef => cases hit;exact .inl got
      | null => cases hit;exact .inr got
      | _ => cases hit
    | object fn => obtain ⟨_,_,hit⟩ := unpack hit;cases hit
    | _ => cases hit
  · rintro (hit|hit) <;> rw [method,hit] <;> rfl

theorem preferred {s h t fn} (first : method s h asyncKey = some (some fn,t)) :
    select s h = capture s true t fn := by
  rw [select,first];rfl

theorem fallback {s h t u fn} (first : method s h asyncKey = some (none,t))
    (second : method s t iteratorKey = some (some fn,u)) :
    select s h = capture s false u fn := by
  rw [select,first];dsimp only [bind,Option.bind];rw [second]

theorem both_missing {s h t u} (first : method s h asyncKey = some (none,t))
    (second : method s t iteratorKey = some (none,u)) :
    select s h = indexed s u := by
  rw [select,first];dsimp only [bind,Option.bind];rw [second]

theorem captured {s h t a fn route} (ok : capture s a h fn = some (route,t)) :
    t = h ∧ fn = mapFn ∧ ∃ g ps, s = .ordinary (some g) ps ∧
      route = .iterating a g generatorId next .initial ∧
      ∀ call, Get call h generatorId nextKey (.object generatorId) h.nodes.length
        (.normal (.object next),h) := by
  cases s with
  | bag => cases ok
  | ordinary gen ps =>
    cases gen with
    | none => cases ok
    | some g =>
      obtain ⟨_,first,ok⟩ := unpack ok
      obtain ⟨_,_,ok⟩ := unpack ok
      obtain ⟨_,_,ok⟩ := unpack ok
      obtain ⟨v,read,ok⟩ := unpack ok
      cases v with
      | object m =>
        obtain ⟨_,actual,ok⟩ := unpack ok
        cases ok
        unfold guard at first actual
        split at first <;> try cases first
        split at actual <;> try cases actual
        have same : m = next := by assumption
        subst m
        exact ⟨rfl,by assumption,g,ps,rfl,rfl,Indexed.get_data read⟩
      | _ => cases ok
end JsProof.Test262.AsyncIteratorObserve

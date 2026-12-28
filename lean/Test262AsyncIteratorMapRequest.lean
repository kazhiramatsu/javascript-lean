import Test262AsyncIteratorMapRealm

/-!
For yield* the adapter receives an explicit undefined argument.
The underlying intrinsic ArrayIterator.prototype.next ignores its
arguments. The two promises have distinct reaction checkpoints in
the async delegate. A user next() returning {value:prom} fulfills
with that object immediately and does not await its property.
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

open AsyncFromSync (Step Phase)

def forwarded (h : Memory) (i fn : Nat) (args : List V) : Option (Bool × Item × Memory) := do
  guard (decide (fn = next))
  match args with
  | [] | [.primitive .undef] => AsyncIteratorCopy.nextSync h i fn []
  | _ => none

theorem ignores_argument (h : Memory) (i fn : Nat) :
    forwarded h i fn [.undef] = forwarded h i fn [] := rfl

def underlying (x : Item) (done : Bool) : AsyncFromSync.Generator :=
  {iter:={next:=.object (.values done x.wrapper)}}

def nested (phase : Phase) (x : Item) (done : Bool) : Step :=
  AsyncFromSync.advance (underlying x done) phase request

theorem two_waits (a : Phase) (live : a ≠ .completed) (v : Payload) (d : Bool) :
    let result := AsyncFromSync.Result.item v d
    nested a ⟨v,false⟩ d =
      ⟨(if a = .suspendedStart then [.get .next] else []) ++
        [.call ⟨.next,some .undef⟩,.readDone,.readValue,.promiseResolve (.plain v),
          .pause (.wrapper result),.pause (.adapter result)],
        if d then .item .undef true else result⟩ := by
  cases a with
  | completed => exact False.elim (live rfl)
  | _ => cases d <;> rfl

def inner (phase : Phase) (h : Memory) (i fn : Nat) : Option (Step × Memory × Generator) := do
  let (done,x,t) ← forwarded h i fn [.undef]
  return (nested phase x done,t,.active i fn)

def single (i : Nat) : Step × Nat :=
  if i > 0 then (⟨[],.item .undef true⟩,i)
  else (⟨[],.item .saved false⟩,i+1)

theorem untouched :
    single 0 = (⟨[],.item .saved false⟩,1) ∧
      single 1 = (⟨[],.item .undef true⟩,1) := ⟨rfl,rfl⟩

def Generator.advance (g : Generator) (phase : Phase) (h : Memory) :
    Option (Step × Memory × Generator) := do
  match g with
  | .loop body =>
    guard (phase = body.cursor.phase)
    let (step,t) ← body.advance
    return (step,h,.loop t)
  | .delegate =>
    guard (phase = .suspendedStart)
    let (.sync i fn,t) ← AsyncIteratorCopy.route (.object source) h | none
    inner phase t i fn
  | .active i fn =>
    guard (phase = .suspendedYield)
    inner phase h i fn
  | .wrapped i =>
    let (step,t) := single i
    return (step,h,.wrapped t)

theorem first_delegate {phase : Phase} {h t : Memory} {step g}
    (ok : Generator.delegate.advance phase h = some (step,t,g)) :
    ∃ i fn u, AsyncIteratorCopy.route (.object source) h = some (.sync i fn,u) ∧
      phase = .suspendedStart ∧ g = .active i fn ∧
      ∃ d x, forwarded u i fn [.undef] = some (d,x,t) ∧ step = nested phase x d := by
  obtain ⟨_,test,ok⟩ := unpack ok
  obtain ⟨⟨r,u⟩,path,ok⟩ := unpack ok
  cases r with
  | sync i fn =>
    obtain ⟨⟨d,x,w⟩,read,ok⟩ := unpack ok
    cases ok
    refine ⟨_,_,_,path,?_,rfl,d,x,read,rfl⟩
    unfold guard at test
    split at test
    · assumption
    · cases test
  | _ => cases ok
end JsProof.Test262.AsyncIteratorMap

import Test262AsyncIteratorCopyEdits

/-!
The only object input elements are fresh, already fulfilled
Promise.resolve(k) results with an unmodified constructor. Neither
their identity nor their original capability is visible in a result.
For the wrapper reaction the two native sources have equal payloads
but distinct observable protocol operations in the trace.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorCopy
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

open AsyncFromSync (Payload Wrapper)

structure Item where
  value : Payload
  native : Bool

def Item.wrapper (x : Item) : Wrapper :=
  if x.native then .fulfilled x.value else .plain x.value

def resolved (i : Nat) : List (Nat × Nat) → Option Nat
  | [] => none
  | (j,n)::rest => if i = j then some n else resolved i rest

def convert (promises : List (Nat × Nat)) : V → Option Item
  | .primitive .undef => some ⟨.undef,false⟩
  | .primitive (.number n) => do
    let k ← Arrays.asLength n
    guard (decide (n = .ofNat k))
    return ⟨.num k,false⟩
  | .primitive (.text t) => some ⟨.text t,false⟩
  | .object i => do
    let n ← resolved i promises
    return ⟨.num n,true⟩
  | _ => none

theorem plain_value {promises d x} (ok : convert promises (.primitive d) = some x) :
    x.wrapper = .plain x.value ∧ x.value.value = .scalar d := by
  cases d with
  | undef | text => cases ok;exact ⟨rfl,rfl⟩
  | number n =>
    obtain ⟨k,_,ok⟩ := unpack ok
    obtain ⟨_,eq,ok⟩ := unpack ok
    cases ok
    cases of_decide_eq_true (guarded eq)
    exact ⟨rfl,rfl⟩
  | _ => cases ok

theorem recorded {i n ps} (hit : resolved i ps = some n) : (i,n) ∈ ps := by
  induction ps with
  | nil => cases hit
  | cons e es ih =>
    obtain ⟨j,m⟩ := e
    rw [resolved] at hit
    split at hit
    · next eq =>
      cases eq;cases hit;exact .head _
    · exact .tail _ (ih hit)

theorem native_value {promises i x} (ok : convert promises (.object i) = some x) :
    x.wrapper = .fulfilled x.value ∧
      ∃ n, (i,n) ∈ promises ∧ x.value = .num n := by
  obtain ⟨n,hit,ok⟩ := unpack ok
  cases ok
  exact ⟨rfl,_,recorded hit,rfl⟩

def request : AsyncFromSync.Request := ⟨.next,none⟩

def plan (x : Item) (done : Bool) :=
  AsyncFromSync.adapter {next:=.object (.values done x.wrapper)} request

theorem events (x : Item) (done : Bool) :
    plan x done =
      ⟨[.call request,.readDone,.readValue,.promiseResolve x.wrapper,
        .pause (.wrapper (.item x.value done))],.item x.value done⟩ := by
  obtain ⟨v,b⟩ := x
  cases b <;> rfl

def nextSync (h : Memory) (i fn : Nat) (promises : List (Nat × Nat)) :
    Option (Bool × Item × Memory) := do
  let (.normal (.object out),t) := IteratorCells.invoke fn (.object i) [] h | none
  let .primitive (.flag done) ← Indexed.read t out doneKey | none
  let v ← Indexed.read t out valueKey
  return (done,← convert promises v,t)

theorem read_result {h i fn promises done item t} (ok :
    nextSync h i fn promises = some (done,item,t)) :
    ∃ out v, IteratorCells.invoke fn (.object i) [] h = (.normal (.object out),t) ∧
      Get IteratorCells.invoke t out doneKey (.object out) t.nodes.length
        (.normal (.primitive (.flag done)),t) ∧
      Get IteratorCells.invoke t out valueKey (.object out) t.nodes.length (.normal v,t) ∧
      convert promises v = some item := by
  unfold nextSync at ok
  split at ok
  · next id u made =>
    obtain ⟨d,read,rest⟩ := unpack ok
    cases d with
    | primitive d =>
      cases d with
      | flag b =>
        obtain ⟨v,got,rest⟩ := unpack rest
        obtain ⟨_,entry,rest⟩ := unpack rest
        cases rest
        exact ⟨_,_,made,Indexed.get_data read _,Indexed.get_data got _,entry⟩
      | _ => cases rest
    | _ => cases rest
  · cases ok
end JsProof.Test262.AsyncIteratorCopy

import Test262AsyncIteratorMapRead

/-!
Synchronous and asynchronous producers have the same lexical
loop order. The increment is performed on normal resumption after
yield. A synchronous result is adapted by Async-from-Sync. In the
asynchronous generator the yield itself awaits the fulfilled number.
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

set_option exponentiation.threshold 4096

def scalar (x : Nat) := Async.Value.scalar (.number (.ofNat x))

def multiply (x y : Nat) (v : Async.Value) : Option Nat := do
  let result ← AsyncPromiseMixed.compute .times x y v
  guard (decide (result = .ofNat (x*y)))
  return x*y

theorem exact_product {x y v n} (ok : multiply x y v = some n) :
    n = x*y ∧ v = scalar x ∧
    (Number.ofNat x).finiteUnits = some (false,x*2^1074) ∧
    (Number.ofNat y).finiteUnits = some (false,y*2^1074) ∧
    (Number.ofNat n).finiteUnits = some (false,(x*y)*2^1074) := by
  obtain ⟨a,productDone,ok⟩ := unpack ok
  obtain ⟨_,equal,ok⟩ := unpack ok
  cases ok
  have eq := of_decide_eq_true (guarded equal)
  subst a
  obtain ⟨⟨u,vx,xok⟩,yok,product⟩ := AsyncPromiseMixed.exact_arithmetic productDone
  obtain ⟨_,test,_⟩ := unpack productDone
  have v0 : v = scalar x := (Async.Value.same_iff _ _).mp (guarded test)
  have ux := vx.symm.trans v0
  unfold scalar at ux
  injection ux with ux
  injection ux with ux
  subst u
  exact ⟨rfl,v0,xok,yok,product⟩

inductive Cursor where
  | initial
  | pausedAt (i : Nat)
  | exhausted
  deriving DecidableEq

def Cursor.index : Cursor → Option Nat
  | .initial => some 0
  | .pausedAt i => some (i+1)
  | .exhausted => none

def Cursor.phase : Cursor → AsyncFromSync.Phase
  | .initial => .suspendedStart
  | .pausedAt _ => .suspendedYield
  | .exhausted => .completed

structure Loop where
  isAsync : Bool
  count : Nat
  factor : Nat
  cursor : Cursor := .initial

def emit (isAsync : Bool) (v : Payload) (done : Bool) : AsyncFromSync.Step :=
  if isAsync then
    let r := AsyncFromSync.Result.item v done
    ⟨if done then [] else [.pause (.wrapper r)],r⟩
  else AsyncIteratorCopy.plan ⟨v,false⟩ done

def Loop.advance (g : Loop) : Option (AsyncFromSync.Step × Loop) := do
  let i ← g.cursor.index
  guard (decide (i ≤ 2^53 ∧ g.count ≤ 2^53))
  if i < g.count then
    let x ← multiply i g.factor (scalar i)
    return (emit g.isAsync (.num x) false,{g with cursor:=.pausedAt i})
  return (emit g.isAsync .undef true,{g with cursor:=.exhausted})

theorem emitted (v : Payload) (a done : Bool) :
    (emit a v done).result = .item v done := by cases a <;> cases done <;> rfl

theorem awaited (v : Payload) :
    (emit true v false).events = [.pause (.wrapper (.item v false))] ∧
    (emit false v false).events =
      [.call request,.readDone,.readValue,.promiseResolve (.plain v),
       .pause (.wrapper (.item v false))] := ⟨rfl,rfl⟩

theorem Loop.transition {g t : Loop} {step} (ok : g.advance = some (step,t)) :
    ∃ i, g.cursor.index = some i ∧ i ≤ 2^53 ∧ g.count ≤ 2^53 ∧
    ((i < g.count ∧ t = {g with cursor:=.pausedAt i} ∧
      step = emit g.isAsync (.num (i*g.factor)) false ∧
      t.cursor.index = some (i+1) ∧
      (Number.ofNat (i*g.factor)).finiteUnits = some (false,(i*g.factor)*2^1074)) ∨
     (g.count ≤ i ∧ t = {g with cursor:=.exhausted} ∧
      step = emit g.isAsync .undef true ∧ t.cursor.index = none)) := by
  obtain ⟨i,hit,ok⟩ := unpack ok
  obtain ⟨_,guardedCount,rest⟩ := unpack ok
  obtain ⟨ix,len⟩ := of_decide_eq_true (guarded guardedCount)
  refine ⟨i,hit,ix,len,?_⟩
  split at rest
  · next more =>
    obtain ⟨x,prod,rest⟩ := unpack rest
    cases rest
    obtain ⟨eq,_,_,_,exactNum⟩ := exact_product prod
    subst x
    exact .inl ⟨more,rfl,rfl,rfl,exactNum⟩
  · next done =>
    cases rest
    exact .inr ⟨Nat.le_of_not_gt done,rfl,rfl,rfl⟩
end JsProof.Test262.AsyncIteratorMap

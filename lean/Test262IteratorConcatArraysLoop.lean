import Test262IteratorConcatArraysArray

/-!
The for-loop reads array.length at each test. Both the source and
reference array live in the same changing heap. Expansion of the
argument list and iteration of the resulting helper are independent.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorConcatArrays
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum number)
open IteratorPlan (Method staticRead hidden iterProto iterCtor)
open IteratorTrace (Memory Response Cell data root setLocal localValue stuck)
open Iteration (Record)
open Iteration.Helper (Request)
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey valueKey doneKey)
open IteratorStream (completed complete_ok Source iteratorKey)
open IteratorFrom (func cfg)
open IteratorBox.Driver (Actions)
open IteratorTrace (save sequence result)
open IteratorInner (extend mapActions)
open IteratorTrace (bump)
open IteratorBox.Driver (core byRequest property)
open Iteration.Helper (phase)
open IteratorTrace (helperProto)
open IteratorPlan (Binding)
open IteratorFrom (ObjectResult)
open IteratorTrace (reserve)
open IteratorConcat (Session installed begin ask)
open IteratorInner.ValuesPath (atNat beginAt actions)
open IteratorTrace (arrayProto arrayObject valuesFn)

def length (h : Memory) (i : ObjectId) : Option Nat := do
  let .primitive (.number n) ← staticRead h i Assign.lengthKey | none
  atNat n

def read (a : Actions) (s : Session) (h : Memory) (expectedDone : Datum) :
    Option (Session × V × Memory) := do
  let (next,.normal (.object j),z) ← ask a s h .next | none
  guard (decide (staticRead z j doneKey = some (.primitive expectedDone)))
  return (next,← staticRead z j valueKey,z)

theorem observed {a s h d next v z} (ok : read a s h d = some (next,v,z)) :
    ∃ j, IteratorConcat.Asked a s h .next next (.normal (.object j),z) ∧
      staticRead z j doneKey = some (.primitive d) ∧ staticRead z j valueKey = some v := by
  obtain ⟨⟨q,exit,t⟩,ran,rest⟩ := unpack ok
  cases exit with
  | normal x =>
    cases x with
    | object j =>
      obtain ⟨_,done,rest⟩ := unpack rest
      obtain ⟨y,value,eq⟩ := unpack rest
      cases eq
      exact ⟨_,IteratorConcat.asked ran,of_decide_eq_true (guarded done),value⟩
    | _ => cases rest
  | _ => cases rest

def loop (i : ObjectId) (p : Loop) : Nat → Nat → Session → Memory → Option Memory
  | 0,_,_,_ => none
  | fuel+1,n,s,h => do
    let k ← length h i
    if n < k then
      let (next,v,t) ← read actions s h p.live
      guard (decide (staticRead t i (Assign.indexKey n) = some v))
      loop i p fuel (n+1) next t
    else
      let (_,v,t) ← read actions s h p.finalDone
      guard (decide (v = .primitive p.finalValue))
      return t

inductive Visited (i : ObjectId) (p : Loop) : Nat → Session → Memory → Memory → Prop
  | stop (endAt : length h i = some k) (stop : ¬ n < k)
      (last : read actions s h p.finalDone = some (next,.primitive p.finalValue,t)) :
      Visited i p n s h t
  | next (check : length h i = some k) (live : n < k)
      (fresh : read actions s h p.live = some (a,v,t))
      (matched : staticRead t i (Assign.indexKey n) = some v)
      (rest : Visited i p (n+1) a t z) : Visited i p n s h z

theorem visited {i p fuel n s h z} (ok : loop i p fuel n s h = some z) :
    Visited i p n s h z := by
  induction fuel generalizing n s h with
  | zero => cases ok
  | succ fuel ih =>
    obtain ⟨k,endAt,rest⟩ := unpack ok
    split at rest
    next yes =>
      obtain ⟨⟨a,v,t⟩,read,rest⟩ := unpack rest
      obtain ⟨_,hit,ran⟩ := unpack rest
      exact .next endAt yes read (of_decide_eq_true (guarded hit)) (ih ran)
    next no =>
      obtain ⟨⟨a,v,t⟩,last,rest⟩ := unpack rest
      obtain ⟨_,hit,eq⟩ := unpack rest
      cases eq
      have equal : v = .primitive p.finalValue := of_decide_eq_true (guarded hit)
      cases equal
      exact .stop endAt no last

theorem Visited.unique {i p n s h z t} (a : Visited i p n s h z) (b : Visited i p n s h t) :
    z = t := by
  induction a with
  | stop endAt stop last =>
    cases b with
    | stop endAt' stop' last' =>
      exact (Prod.mk.inj (Prod.mk.inj (Option.some.inj (last.symm.trans last'))).2).2
    | next check live =>
      cases Option.some.inj (check.symm.trans endAt)
      exact False.elim (stop live)
  | next check live fresh matched rest ih =>
    cases b with
    | stop endAt stop =>
      cases Option.some.inj (check.symm.trans endAt)
      exact False.elim (stop live)
    | next _ _ read _ later =>
      cases Option.some.inj (fresh.symm.trans read)
      exact ih later

def check (p : Loop) : Option Memory := do
  let (s,i,h) ← setup p.source
  loop i p 33 0 s h
end JsProof.Test262.IteratorConcatArrays

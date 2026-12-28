import Test262ArrayConcatProxyAccess

/-!
The argument expression can be the proxy binding or a handle.proxy
read. Method selection and argument evaluation precede invocation.
Check the final outcome before inspecting any result length.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayConcatProxy
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (State Memory plain literal Elements)
open IteratorCells.Read (binding value array)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned bool endLine)
open ArrayPrepare.Read (small raises endRaises)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId rangeProto freshError exception)
open ArrayEdge (pushId push)
open IteratorCells.Id (objectCtor)
open Assignments (ascii)
open ArrayEdge.Read (throwing)
open IteratorMutate (setValue assigned)
open ArrayConcatItems (spread spreadKey symbolCtor methodKey Reads)
open Proxies (Link)


def argument (a : Registry) (h : Memory) (c : Call) : Option Nat := do
  let i ← lookup h c.ref
  if c.handle then
    let p ← a.handle i
    guard (checkedField h i proxyKey (.object p.proxy))
    return p.proxy
  guard (a.plainIds.contains i || a.arrays.contains i || (a.entry i).isSome)
  return i

def Evaluated (a : Registry) (h : Memory) (c : Call) (j : Nat) :=
  ∃ i, Reads h global (key c.ref) (.object i) ∧
    if c.handle then ∃ p, a.handle i = some p ∧ j = p.proxy ∧ Reads h i proxyKey (.object j)
    else j = i

theorem evaluated {a h c j} (ok : argument a h c = some j) : Evaluated a h c j := by
  obtain ⟨i,read,ok⟩ := unpack ok
  refine ⟨i,global_read read,?_⟩
  cases e : c.handle with
  | false =>
    rw [e] at ok
    obtain ⟨_,_,done⟩ := unpack ok
    cases done
    rfl
  | true =>
    rw [e] at ok
    obtain ⟨p,linked,ok⟩ := unpack ok
    obtain ⟨_,yes,ok⟩ := unpack ok
    cases ok
    exact ⟨p,linked,rfl,checked_get (guarded yes)⟩

def Call.values (c : Call) (i : Nat) : List V :=
  (c.first.toList.map Value.primitive) ++ [.object i]

def Call.prepare (c : Call) (h : Memory) := h.setNode source (literal c.items)

def accepts (out : Reply) : Option Nat → Bool
  | none => match out.1 with
    | .typeError => true
    | _ => false
  | some n => match out.1 with
    | .normal (.object j) => checkedField out.2 j lengthKey (num n)
    | _ => false

def Expected (out : Reply) : Option Nat → Prop
  | none => out.1 = .typeError
  | some n => ∃ j, out.1 = .normal (.object j) ∧ Reads out.2 j lengthKey (num n)

theorem expected_result {out goal} (ok : accepts out goal = true) : Expected out goal := by
  obtain ⟨status,t⟩ := out
  cases goal with
  | none => cases status <;> cases ok; rfl
  | some n =>
    cases status with
    | normal v =>
      cases v with
      | object j => exact ⟨j,rfl,checked_get ok⟩
      | _ => cases ok
    | _ => cases ok

def test (a : Registry) (h : Memory) (c : Call) (goal : Option Nat) : Option Memory := do
  let u := c.prepare h
  guard (checkedField u source methodKey (.object methodId))
  let i ← argument a u c
  let out ← ArrayConcat.invoke a.ops u (.object source) (c.values i) 25
  guard (!out.2.extra.bad && accepts out goal)
  return out.2

def Observation (a : Registry) (h : Memory) (c : Call) (goal : Option Nat) (t : Memory) :=
  let u := c.prepare h
  Reads u source methodKey (.object methodId) ∧
    ∃ i status n, Evaluated a u c i ∧
      ArrayConcat.Executes a.ops u (.object source) (c.values i) (status,t) n ∧
      t.extra.bad = false ∧ Expected (status,t) goal

theorem observed {a h c goal t} (ok : test a h c goal = some t) :
    Observation a h c goal t := by
  obtain ⟨_,method,ok⟩ := unpack ok
  obtain ⟨i,arg,ok⟩ := unpack ok
  obtain ⟨⟨status,u⟩,steps,ok⟩ := unpack ok
  obtain ⟨_,check,ok⟩ := unpack ok
  cases ok
  obtain ⟨safe,eq⟩ := Bool.and_eq_true_iff.mp (guarded check)
  obtain ⟨n,ran,_⟩ := ArrayConcat.invoke_iff.mp steps
  exact ⟨checked_get (guarded method),i,status,n,evaluated arg,ran,
    by simpa only [Bool.not_eq_true'] using safe,expected_result eq⟩
end JsProof.Test262.ArrayConcatProxy

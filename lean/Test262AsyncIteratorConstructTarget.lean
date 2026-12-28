import Test262AsyncIteratorConstructRead
import ObjectArrayIndex

/-!
Rest parameters are copied from the actual constructor arguments.
A fresh receiver has its own descriptor vector. A class length setter
lives on the prototype and is reached only by the final Set.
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

def ctor := IteratorCells.Id.objectCtor
def template := IteratorCells.Id.control
def setter := IteratorCells.Id.throwFn

def locked (v : Nat) := Descriptor.data (ArrayFrom.index v) true true false
def modifiable (v : Nat) := Descriptor.data (ArrayFrom.index v) false true true
def poison := Descriptor.accessor none (some setter) false true
def ordinary : Object := {prototype:=some template}

def Builder.prototype (b : Builder) : Object :=
  let proto := plain.put (key "constructor") (.data (.object ctor) true false true)
  match b with
  | .setter => proto.put lengthKey poison
  | _ => proto

def Builder.function : Builder → Option Object
  | .nonConstructor n xs =>
    let h := AsyncIteratorCopy.plainInput plain (some n) xs
    h.heap.node source
  | .setter => some (plain.put (key "prototype") (.data (.object template) false false false))
  | _ => some (plain.put (key "prototype") (.data (.object template) true false false))

def Builder.bind (b : Builder) (h : Memory) : Option Memory := do
  match b with
  | .intrinsic => return h
  | _ => return (h.setNode ctor (← b.function)).setNode template b.prototype

def invoke (target : Nat) : Calls State := fun fn receiver args h =>
  if fn = setter ∧ receiver = .object target ∧ args.length = 1 then
    IteratorCells.thrown h
  else IteratorCells.bad h

def fill (seed : Nat) (o : Object) : Nat → Option Object
  | 0 => some o
  | k+1 => do
    let a ← fill seed o k
    guard (decide (k < Arrays.maxLength))
    Properties.define a (indexKey k) (.full (modifiable seed))

def Builder.initialize (b : Builder) (h : Memory) (i : Nat) : Option Memory := do
  match b with
  | .setter | .records => return h
  | .fixed seed =>
    let o ← h.node i
    let o ← Properties.define o (indexKey 0) (.full (locked seed))
    return h.setNode i o
  | .readonly seed =>
    let o ← h.node i
    let o ← Properties.define o lengthKey (.full (modifiable seed))
    return h.setNode i o
  | .slots n seed =>
    let (.normal _,t) ← strictSet (invoke i) h i lengthKey (ArrayFrom.index n)
      (.object i) h.nodes.length | none
    let o ← t.node i
    let a ← fill seed o n
    return t.setNode i a
  | _ => none

abbrev Log := List (List V)

structure Created where
  heap : Memory
  id : Nat
  calls : Log

def Builder.build (b : Builder) (h : Memory) (size : Option Nat) (calls : Log) :
    Option Created := do
  if b.isArray then
    let (.normal i,t) ← IteratorCells.arrayTarget h size | none
    return ⟨t,i,calls⟩
  let .object proto ← Indexed.read h ctor (key "prototype") | none
  guard (decide (proto = template))
  let (i,t) := h.allocate ordinary
  let calls := match b with
    | .records => calls ++ [ArrayFrom.args size]
    | _ => calls
  return ⟨← b.initialize t i,i,calls⟩

def Builder.define (b : Builder) (h : Memory) (target k : Nat) (x : V) :=
  if b.isArray then ArrayFrom.arrayDefine h target k x
  else ArrayFrom.ordinaryDefine h target k x

def Builder.finish (b : Builder) (h : Memory) (target k : Nat) :=
  if b.isArray then ArrayFrom.arrayLength h target k
  else ArrayFrom.ordinaryLength (IteratorCells.hooks (invoke target)) h target k

theorem actual_arguments (h : Memory) (size : Option Nat) (calls : Log)
    (bound : Indexed.read h ctor (key "prototype") = some (.object template)) :
    Builder.records.build h size calls = some
      ⟨(h.allocate ordinary).2,h.nodes.length,calls ++ [ArrayFrom.args size]⟩ := by
  unfold Builder.build
  rw [bound];rfl

theorem argument_counts (n : Nat) :
    ArrayFrom.args none = [] ∧ ArrayFrom.args (some n) = [ArrayFrom.index n] := ⟨rfl,rfl⟩
end JsProof.Test262.AsyncIteratorConstruct

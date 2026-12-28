import Test262IteratorCopyRealm

/-!
Allocate the destination after GetMethod and before opening the
iterator. A non-configurable index blocks descriptor creation even
when writable. An inherited length setter sees the allocated receiver.
The same unsupported flag propagates through an ignored close failure.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorCopy
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take word text datum number Reader)
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assign (lengthKey indexKey)
open IteratorObjects (iteratorKey)


def receiver : Object := {prototype:=some Id.proto}

def lockedFields : Properties.Fields :=
  {writable:=some true,configurable:=some false}

def sealed : Object :=
  {receiver with properties:=[(lengthKey,.fresh (ArrayFrom.index 0))],extensible:=false}

def setup (ctor : Constructor) : Option Object :=
  match ctor with
  | .locked => Properties.define receiver (indexKey 0) lockedFields
  | .sealed => some sealed
  | .setter | .throwing => some receiver
  | .array => none

def construct (a : Attempt) (h : Memory) (c : V) (size : Option Nat) :
    Option (Outcome State ObjectId) := do
  if c = .object Id.arrayCtor then return ← ArrayFrom.arrayTarget Id.arrayProto h size
  guard (c = .object Id.ctor)
  let o ← setup a.ctor
  let (i,t) := h.allocate o
  let u := {t with extra := {t.extra with log:=(Id.ctor,.object i,ArrayFrom.args size)::t.extra.log}}
  if a.ctor = .throwing then return Outcome.map (fun _ => i) (exception u)
  return (.normal i,u)

def ops (a : Attempt) : ArrayFrom.Ops State where
  hooks := hooks a
  length := ArrayFrom.lengthOf (hooks a)
  construct := construct a
  define := if a.ctor = .array then ArrayFrom.arrayDefine else ArrayFrom.ordinaryDefine
  finish := if a.ctor = .array then ArrayFrom.arrayLength else ArrayFrom.ordinaryLength (hooks a)

def Attempt.run (a : Attempt) :=
  ArrayFrom.run a.context (ops a) 40 (initial a) .start

theorem locked_initial :
    Properties.Applied receiver (indexKey 0) lockedFields
      (receiver.put (indexKey 0) (.data .undef true false false)) :=
  Properties.define_iff.mp rfl

theorem locked_rejects (x : V) :
    ¬ ∃ t, Properties.Applied (receiver.put (indexKey 0) (.data .undef true false false))
      (indexKey 0) (.full (.fresh x)) t :=
  Properties.rejected_iff.mp rfl

theorem sealed_rejects (x : V) :
    ¬ ∃ t, Properties.Applied sealed (indexKey 0) (.full (.fresh x)) t :=
  Properties.rejected_iff.mp rfl

theorem through_setter (a : Attempt) (setter : a.ctor = .setter) :
    let t := ((initial a).allocate receiver).2
    let result := ArrayFrom.ordinaryLength (hooks a) t Id.first 0
    ∃ u j, result = some (.throwValue (.object j),u) ∧
      u.extra.log = [(Id.setter,.object Id.first,[ArrayFrom.index 0])] ∧ u.extra.error = some j := by
  cases a
  cases setter
  exact ⟨_,_,rfl,rfl,rfl⟩

theorem return_kept (a : Attempt) (h : Memory) (err : V)
    (found : Get (hooks a).call h Id.iter returnKey (.object Id.iter) h.nodes.length
      (.normal (.object Id.close),h)) :
    Assignment.Closing.close (A:=V) (hooks a) h Id.iter (.throwValue err) =
      some (.throwValue err,(invoke a Id.close (.object Id.iter) [] h).2) :=
  Assignment.Closing.keep_original found err
end JsProof.Test262.IteratorCopy

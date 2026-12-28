import Test262ArrayBorrowRead

/-!
Ordinary receivers and materialized String exotic receivers. Mutating
methods require success from Set and DeleteProperty even in sloppy code.
Method and call slots are separate lookups.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayBorrow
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
open IteratorMutate (setValue assigned)
open Assignments (ascii)

open ArrayCopy (boolProto)
open ArrayAt.Read (series)
open IteratorCells.Id (numberProto stringProto)

def symbolProto := 28
def bigintProto := 29

def Kind.id : Kind → ObjectId
  | .number => numberProto
  | .string => stringProto
  | .bigint => bigintProto
  | .symbol => symbolProto
  | .boolean => boolProto

def proto : V → Option ObjectId
  | .symbol .. => some symbolProto
  | .primitive (.text ..) => some stringProto
  | .primitive (.number ..) => some numberProto
  | .primitive (.big ..) => some bigintProto
  | .primitive (.flag ..) => some boolProto
  | _ => none

def box := Assign.freshBox proto IteratorCells.wrappers.remember

def requireOK (result : Outcome State Bool) := Outcome.map (fun _ => ()) (Deletion.enforce true result)

def put (h : Memory) (i : ObjectId) (k : Key) (v : V) :=
  (Objects.set ArrayCopy.inactive h i k v (.object i) h.nodes.length).map requireOK

def erase (h : Memory) (i : ObjectId) (k : Key) :=
  (Deletion.remove h i k).map requireOK

def ops : ArrayRange.Ops State :=
  let a := ArrayCopy.range .plain ArrayCopy.inactive
  {a with edit := {a.edit with base := {a.edit.base with box := box}, put := put, erase := erase}}

def blank := ArrayCopy.initial .replaced plain plain plain

def name : ArrayEnds.Method → String
  | .push => "push"
  | .pop => "pop"
  | .shift => "shift"
  | .unshift => "unshift"

def slot : ArrayEnds.Method → Nat
  | .push => pushId
  | .pop => methodId
  | .shift => ArrayCopy.numberId
  | .unshift => ArrayCopy.speciesId

def ends :=
  let a := [.push,.pop,.shift,.unshift].foldl (fun o (m : ArrayEnds.Method) =>
      Object.put o (key (name m)) (.data (.object (slot m)) true false true))
    IteratorCells.arrayPrototype
  blank.setNode arrayProto a

def sorting := blank.setNode arrayProto
  (IteratorCells.arrayPrototype.put (key "sort") (.data (.object methodId) true false true))

theorem installed (m : ArrayEnds.Method) : ArrayEdge.resolved ends (name m) (slot m) = true := by
  cases m <;> rfl

variable {h t : Memory} {i : ObjectId} {k : Key} {v : V} {s : Text}
  {out : Outcome State Unit}

theorem string_lookup (ok : box h (.primitive (.text s)) = some (.normal i,t)) :
    h.node i = none ∧ t.extra.wrapped = some (i,.primitive (.text s)) ∧
      ∃ o, t.node i = some o ∧ o.prototype = some stringProto ∧
        ∀ q, o.own q = StringIndex.own s (StringIndex.base (some stringProto) s) q := by
  obtain ⟨j,o,made,eq,new,hit,stored,_⟩ := Assign.freshBox_effect ok
  cases eq
  exact ⟨new,by rw [show t.extra = _ from stored];rfl,
    o,hit,Lineage.boxed_prototype _ made,StringIndex.wrapper made⟩

theorem written (ok : put h i k v = some out) :
    ∃ r, Set ArrayCopy.inactive h i k v (.object i) h.nodes.length r ∧ requireOK r = out := by
  obtain ⟨r,step,rest⟩ := Assign.map_some ok
  exact ⟨r,set_iff.mpr step,rest⟩

theorem deleted (ok : erase h i k = some out) :
    ∃ r, Deletion.Removed h i k r ∧ requireOK r = out := by
  obtain ⟨r,step,rest⟩ := Assign.map_some ok
  exact ⟨r,Deletion.remove_iff.mp step,rest⟩

theorem reject (h : Memory) : requireOK (.normal false,h) = (.typeError,h) := rfl

def next {α : Type} (f : Memory → α → Option Memory) :
    Memory → List α → Option Memory
  | h,[] => some h
  | h,c::cs => do next f (← f h c) cs

inductive Ran {α : Type} (rel : Memory → α → Memory → Prop) : Memory → List α → Memory → Prop where
  | endOf : Ran rel u [] u
  | step : rel u c v1 → Ran rel v1 cs w → Ran rel u (c::cs) w

theorem threaded {α : Type} {f : Memory → α → Option Memory}
    {rel : Memory → α → Memory → Prop} {xs : List α}
    (step : ∀ {h c t}, f h c = some t → rel h c t)
    (done : next f h xs = some t) : Ran rel h xs t := by
  induction xs generalizing h with
  | nil => cases done;exact .endOf
  | cons c cs ih =>
    rw [next] at done
    obtain ⟨_,first,last⟩ := unpack done
    exact .step (step first) (ih last)
end JsProof.Test262.ArrayBorrow

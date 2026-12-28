import Test262ArrayRangeAbruptProxy

/-!
Build the primitive edit operations. Proxies with has or deleteProperty
handlers cannot silently fall through to an ordinary Set path. A missing
own setter, handler throw and strict deletion failure stay distinct.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayRangeAbrupt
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

open Properties (Fields)
open ArrayThis.Read (eq3)
open ArrayEdge.Read (throwing)
open Proxies

def setter : Calls State := fun fn self args h =>
  if fn = trapId ∧ self = .object source ∧ args.length = 1 then
    ArrayCopy.raise ArrayCopy.testProto h
  else
    ArrayCopy.unknown h

def put (h : Memory) (i : ObjectId) (k : Key) (v : V) : Option (Outcome State Unit) := do
  guard (decide (i = source))
  (Objects.set setter h i k v (.object i) h.nodes.length).map ArrayBorrow.requireOK

def erase (trap : Trap) (h : Memory) (i : ObjectId) (k : Key) :=
  (Removal.run (hooks trap deleteKey) h i k).map ArrayBorrow.requireOK

def ops : Effect → ArrayRange.Ops State
  | .define .. =>
    let a := ArrayBorrow.ops
    {a with edit := {a.edit with put:=put}}
  | .trap x =>
    let a := ArrayBorrow.ops
    {a with edit := {a.edit with
      base := {a.edit.base with get:=address,has:=Presence.run (hooks x hasKey)}
      erase := erase x
      put := fun _ _ _ _ => none}}

variable {h : Memory} {i : ObjectId} {k : Key} {x : Trap} {v : V} {out : Outcome State Unit}

theorem put_iff : put h i k v = some out ↔
    i = source ∧ ∃ r, Set setter h i k v (.object i) h.nodes.length r ∧
      ArrayBorrow.requireOK r = out := by
  constructor
  · intro ok
    obtain ⟨_,test,rest⟩ := unpack ok
    obtain ⟨r,ran,result⟩ := Assign.map_some rest
    exact ⟨of_decide_eq_true (guarded test),r,set_iff.mpr ran,result⟩
  · rintro ⟨rfl,r,ran,rfl⟩
    exact repack (GeneratorMeta.entrust (decide_eq_true rfl))
      (by rw [set_iff.mp ran];rfl)

theorem delete_iff : erase x h i k = some out ↔
    ∃ r, Removal.Executed (hooks x deleteKey) h i k r ∧ ArrayBorrow.requireOK r = out := by
  constructor
  · intro ok
    obtain ⟨r,ran,next⟩ := Assign.map_some ok
    exact ⟨r,Removal.run_iff.mp ran,next⟩
  · rintro ⟨r,ran,rfl⟩
    rw [erase,Removal.run_iff.mpr ran]
    rfl

theorem has_iff {result} :
    (ops (.trap x)).edit.base.has h i k = some result ↔
      Presence.Executed (hooks x hasKey) h i k result := Presence.run_iff

theorem denied {o : Object} {d : Objects.Descriptor} {field : Text} {desc : Descriptor}
    (found : h.node source = some o) (property : o.own k = some d)
    (locked : d.configurable = false) :
    (ops (.define field desc)).edit.erase h source k = some (.typeError,h) := by
  have no := Deletion.remove_iff.mpr (Deletion.Removed.locked found property locked)
  change ArrayBorrow.erase _ _ _ = _
  rw [ArrayBorrow.erase,no]
  rfl

theorem raised {field : Text} {desc : Descriptor}
    (after : search h source k h.nodes.length =
      some (some ⟨source,.accessor none (some trapId) false false⟩)) :
    (ops (.define field desc)).edit.put h source k v =
      some (.throwValue (exception ArrayCopy.testProto h).1,(exception ArrayCopy.testProto h).2) := by
  apply put_iff.mpr
  refine ⟨rfl,_,⟨_,search_iff.mpr after,.setter⟩,?_⟩
  rfl
end JsProof.Test262.ArrayRangeAbrupt

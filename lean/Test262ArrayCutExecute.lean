import Test262ArrayCutEmpty

/-!
A complete derivation for empty splice retains receiver effects,
including the written numeric length. Every expected value is read
from the post-call global bindings.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayCut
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

open ArrayEdge.Read (throwing)
open IteratorMutate (increment increased)

def normal {α : Type} : Option (Outcome State α) → Option (α × Memory)
  | some (.normal x,t) => some (x,t)
  | _ => none

theorem ordinary {α : Type} {r : Option (Outcome State α)} {x t}
    (ok : normal r = some (x,t)) : r = some (.normal x,t) := by
  cases r with
  | none => cases ok
  | some pair =>
    obtain ⟨v,_⟩ := pair
    cases v <;> cases ok
    rfl

def Trace.run (c : Trace) : Option Memory := do
  guard (ArrayEdge.resolved c.start "splice" spliceId)
  let o := ops c.calls
  let (size,g) ← normal (o.base.get c.start source lengthKey)
  let (n,h) ← normal (o.base.convert g size)
  let (i,t) ← normal (o.allocate h source 0)
  let (_,s) ← normal (o.put t i lengthKey (num 0))
  guard (decide (live s))
  let (_,u) ← normal (o.put s source lengthKey (num (ArraySearch.toLength n)))
  guard (!u.extra.bad)
  guard (checkedField u global getsKey (.primitive c.wantGet))
  guard (checkedField u global setsKey (.primitive c.wantSet))
  guard (checkedField u global capture (.primitive c.wantValue))
  return u

def Observed (u : Memory) (k : Key) (d : Datum) :=
  Get IteratorCells.invoke u global k (.object global) u.nodes.length (.normal (.primitive d),u)

def Trace.Done (c : Trace) (u : Memory) :=
  ArrayEdge.resolved c.start "splice" spliceId = true ∧
  (∃ g n h i t s, Increased c.start g getsKey ∧
    (ops c.calls).base.convert g (.primitive c.size) = some (.normal n,h) ∧
    ArraySpecies.Creates species h source 0 (.normal i,t) ∧
    (ops c.calls).put t i lengthKey (num 0) = some (.normal (),s) ∧
    Stored s u (num (ArraySearch.toLength n)) ∧
    ArrayUpdate.Executes (ops c.calls) c.start (request []) (.normal (.object i),u) 2) ∧
  u.extra.bad = false ∧ Observed u getsKey c.wantGet ∧ Observed u setsKey c.wantSet ∧
    Observed u capture c.wantValue

theorem done {c : Trace} {u} (ok : c.run = some u) : c.Done u := by
  obtain ⟨_,method,rest⟩ := unpack ok
  obtain ⟨⟨_,g⟩,read,rest⟩ := unpack rest
  obtain ⟨⟨n,h⟩,convert,rest⟩ := unpack rest
  obtain ⟨⟨i,t⟩,create,rest⟩ := unpack rest
  obtain ⟨⟨⟨⟩,s⟩,init,rest⟩ := unpack rest
  obtain ⟨_,available,rest⟩ := unpack rest
  obtain ⟨⟨⟨⟩,_⟩,setter,rest⟩ := unpack rest
  obtain ⟨_,valid,rest⟩ := unpack rest
  obtain ⟨_,got,rest⟩ := unpack rest
  obtain ⟨_,set,rest⟩ := unpack rest
  obtain ⟨_,recorded,eq⟩ := unpack rest
  cases eq
  obtain ⟨rfl,bumped⟩ := obtained (ordinary read)
  have captured := saved (of_decide_eq_true (guarded available)) (ordinary setter)
  have prepared := no_args (getter_size (ordinary read) (ordinary convert)) (ordinary create)
  have steps : ArrayEdit.Steps (ops c.calls) t (script i (ArraySearch.toLength n) []).script
      ⟨.normal (),u,(script i (ArraySearch.toLength n) []).script⟩ := by
    rw [empty_script]
    exact .more (a:=.resize i 0) (ordinary init)
      (.more (a:=.resize source (ArraySearch.toLength n)) (ordinary setter) .done)
  exact ⟨guarded method,⟨g,n,h,i,t,s,bumped,ordinary convert,
      ArraySpecies.create_iff.mp (ordinary create),ordinary init,captured,
      ArrayUpdate.Executes.ready (ArrayUpdate.cut_setup.mpr prepared) steps⟩,
    by simpa only [Bool.not_eq_true'] using guarded valid,
    checked_get (guarded got),checked_get (guarded set),checked_get (guarded recorded)⟩
end JsProof.Test262.ArrayCut

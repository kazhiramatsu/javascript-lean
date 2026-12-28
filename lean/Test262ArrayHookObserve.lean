import Test262ArrayHookRun

/-!
Check the post-throw heap. A successful inherited setter did not create
an index on the receiver. The source uses numeric zero, converted here
to the corresponding property key before the ordinary own check.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayHook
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

open ArrayBorrow (slot name)
open ArrayOrder.Read (post)
open Properties (Fields)
open IteratorMutate (increment increased)

def own (h : Memory) : Option Memory := do
  guard (checkedField h source (key "hasOwnProperty") (.object repeated))
  let k := NumberText.spelling (Number.ofNat 0)
  let (.normal (.primitive (.flag false)),t) ←
    OwnCheck.Probe.run ArrayHolder.conversion Symbols.Constant.toPrimitive.id
      (fun _ _ => true) .hasOwnProperty (.object source) (.primitive (.text k)) h | none
  return t

def Missing (h t : Memory) :=
  Get IteratorCells.invoke h source (key "hasOwnProperty") (.object source)
    h.nodes.length (.normal (.object repeated),h) ∧
  ∃ k, NumberText.spelling (Number.ofNat 0) = k ∧ Key.string k = indexKey 0 ∧
    OwnCheck.Probe.Checked ArrayHolder.conversion Symbols.Constant.toPrimitive.id
      (fun _ _ => true) .hasOwnProperty (.object source) (.primitive (.text k)) h
      (.normal (flag false),t)

set_option exponentiation.threshold 4096 in
theorem zero : NumberText.spelling (Number.ofNat 0) = ascii "0" := rfl

theorem zero_key : Key.string (NumberText.spelling (Number.ofNat 0)) = indexKey 0 := by
  rw [zero];rfl

theorem missing {h t} (ok : own h = some t) : Missing h t := by
  obtain ⟨_,found,rest⟩ := unpack ok
  obtain ⟨⟨status,_⟩,ran,done⟩ := unpack rest
  refine ⟨checked_get (guarded found),_,rfl,zero_key,?_⟩
  cases status with
  | normal v =>
    cases v with
    | primitive d =>
      cases d with
      | flag b => cases b <;> cases done;exact OwnCheck.Probe.run_iff.mp ran
      | _ => cases done
    | _ => cases done
  | _ => cases done

def Program.observe (p : Program) (h : Memory) : Option Memory := do
  guard (!h.extra.bad)
  let check := if p.checkOwn then own h else some h
  let t ← check
  guard (checkedField t source lengthKey (num p.wantSize))
  guard (checkedField t global (key p.counter) (num p.wantHits))
  return t

def Observed (p : Program) (h t : Memory) :=
  h.extra.bad = false ∧ (if p.checkOwn then Missing h t else t = h) ∧
  Get IteratorCells.invoke t source lengthKey (.object source) t.nodes.length
    (.normal (num p.wantSize),t) ∧
  Get IteratorCells.invoke t global (key p.counter) (.object global) t.nodes.length
    (.normal (num p.wantHits),t)

theorem observed {p : Program} {h t} (ok : p.observe h = some t) : Observed p h t := by
  obtain ⟨_,valid,rest⟩ := unpack ok
  obtain ⟨_,ownTest,rest⟩ := unpack rest
  obtain ⟨_,size,rest⟩ := unpack rest
  obtain ⟨_,count,done⟩ := unpack rest
  cases done
  refine ⟨by simpa only [Bool.not_eq_true'] using guarded valid,?_,
    checked_get (guarded size),checked_get (guarded count)⟩
  split
  next yes => exact missing ((ite_eq_left yes).symm.trans ownTest)
  next no => exact (Option.some.inj ((ite_eq_right no).symm.trans ownTest)).symm
end JsProof.Test262.ArrayHook

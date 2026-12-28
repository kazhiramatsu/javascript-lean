import Test262AsyncIteratorProxyJobs
import Test262IteratorMutateWrites

/-!
Discard only the result of splice(0), never the writes that clear
the old log. The continuation cut reuses the post-splice object,
whose prototype and complete descriptor list agree with a fresh log.
Neither constructor retains a reference to the preceding result.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorProxy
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
open AsyncIteratorCopy (Item Cell Entries request asyncKey)
open AsyncIteratorObserve (checkArray ArrayContents confirmed orFail fieldLabel logId freshLog)
open AsyncIteratorReject (Parts)
open AsyncIteratorReject.Assertion (allocate waitOn unit)
open Assignments (ascii)

open AsyncIteratorCopy (World Ready Handler ClientState delivered success listen submit
  withHeap nextSync convert awaitValue start settled settlement)

def species : ArraySpecies.Ops State :=
  {IteratorCells.species with
    isArray := fun h i => if i = logId then some (.normal true,h) else none}

def edit : ArrayEdit.Ops State :=
  {IteratorMutate.edit with allocate:=ArraySpecies.create species}

def clear : ArrayUpdate.Request := ⟨.cut .splice,.object logId,[ArrayFrom.index 0]⟩

def cleanup (h : Memory) : Option Memory := do
  let (.normal (.object _),t) ← ArrayUpdate.invoke edit h clear 32 | none
  guard (decide (t.node logId = some freshLog))
  return t

theorem cleared {h t} (ok : cleanup h = some t) :
    t.node logId = some freshLog ∧
      ∃ i work, ArrayUpdate.Executes edit h clear (.normal (.object i),t) work := by
  obtain ⟨⟨status,z⟩,ran,ok⟩ := unpack ok
  cases status with
  | normal v =>
    cases v with
    | object i =>
      obtain ⟨_,equal,done⟩ := unpack ok
      cases done
      obtain ⟨w,exec,_⟩ := ArrayUpdate.invoke_iff.mp ran
      exact ⟨of_decide_eq_true (guarded equal),i,w,exec⟩
    | _ => cases ok
  | _ => cases ok

def Trial.verify (p : Trial) (reset : Bool) : Bool :=
  decide (p.reset = reset) &&
    match p.run with
    | none => false
    | some z => if reset then (cleanup z.extra.ready.heap).isSome else true

def Checked (p : Trial) (reset : Bool) : Prop :=
  p.reset = reset ∧ ∃ z, Finished p z ∧
    (reset = true → ∃ h, cleanup z.extra.ready.heap = some h)

theorem verify_iff {p reset} : Trial.verify p reset = true ↔ Checked p reset := by
  rw [Trial.verify,Bool.and_eq_true]
  constructor
  · rintro ⟨same,ok⟩
    refine ⟨of_decide_eq_true same,?_⟩
    cases ran : p.run with
    | none => rw [ran] at ok;cases ok
    | some z =>
      refine ⟨z,run_iff.mp ran,?_⟩
      intro yes
      subst reset
      rw [ran] at ok
      cases clean : cleanup z.extra.ready.heap with
      | none =>
        change (cleanup z.extra.ready.heap).isSome = true at ok
        rw [clean] at ok;cases ok
      | some h => exact ⟨h,rfl⟩
  · rintro ⟨same,z,ran,post⟩
    refine ⟨decide_eq_true same,?_⟩
    rw [run_iff.mpr ran]
    cases reset with
    | false => rfl
    | true =>
      obtain ⟨h,clean⟩ := post rfl
      change (cleanup z.extra.ready.heap).isSome = true
      rw [clean];rfl
end JsProof.Test262.AsyncIteratorProxy

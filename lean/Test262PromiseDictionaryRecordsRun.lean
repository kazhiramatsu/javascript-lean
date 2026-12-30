import Test262PromiseDictionaryRecordsProjection

/-!
The callback receives the same aggregate object created by the native ledger. Validate every assertion on that object and record which check helper was enabled.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.PromiseDictionaryRecords
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open PromiseDictionaryNative (Observer Guaranteed)
open PromiseDictionary.Check (Context Checked passes checked)

def context (p : Program) (h : Store) (id : ObjectId) : Context :=
  ⟨h,(initial p.source.locals).env,id,p.compare⟩

def watch (p : Program) : Observer := fun h r =>
  match r with
  | .fulfilled (.object id) => passes (context p h id) none p.tests
  | _ => false

def verify (compare : Bool) (p : Program) : Bool :=
  decide (compare = p.compare) &&
    (prepare p.source).any (fun x => PromiseDictionaryNative.verify p.op x true (watch p))

def Passed (compare : Bool) (p : Program) : Prop :=
  compare = p.compare ∧
  ∃ x, prepare p.source = some x ∧ PromiseDictionaryNative.Passed p.op x true (watch p) ∧
    ∃ (t : PromiseDictionaryNative.Machine) (id : ObjectId),
      Guaranteed t.log ∧ t.jobs.queue = [] ∧ t.jobs.unhandled = [] ∧
      t.checks = [.fulfilled (.object id)] ∧ Checked (context p t.log.active.heap id) none p.tests ∧
      t.reports = [PromiseDictionaryNative.success]

theorem observed {p : Program} {h r} (ok : watch p h r = true) :
    ∃ id, r = .fulfilled (.object id) ∧ Checked (context p h id) none p.tests := by
  cases r with
  | rejected _ => cases ok
  | fulfilled v =>
    cases v with
    | object id => exact ⟨id,rfl,checked ok⟩
    | _ => cases ok

theorem verified {helpers : Bool} {p : Program} (ok : verify helpers p = true) : Passed helpers p := by
  rw [verify,Bool.and_eq_true] at ok
  obtain ⟨profile,done⟩ := ok
  cases source : prepare p.source with
  | none => rw [source] at done; cases done
  | some x =>
    rw [source,Option.any_some] at done
    have executed := PromiseDictionaryNative.verified done
    obtain ⟨t,r,state,idle,handled,record,same,reports⟩ := PromiseDictionaryNative.observed executed
    obtain ⟨id,rfl,tests⟩ := observed same
    exact ⟨of_decide_eq_true profile,x,source,executed,t,id,state,idle,handled,record,tests,reports⟩
end JsProof.Test262.PromiseDictionaryRecords

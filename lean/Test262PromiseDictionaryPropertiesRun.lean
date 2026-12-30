import Test262PromiseDictionaryPropertiesProbe
import Test262PromiseDictionaryRecordsProjection

/-!
The callback sees the aggregate on the FIFO verdict heap. A separate terminal observer heap carries propertyHelper's destructive probes. The captured object references remain live after deletion of the corresponding aggregate fields. No remaining callback reads that heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.PromiseDictionaryProperties
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open PromiseDictionary.Check (Context Checked item passes checked)
open PromiseDictionaryRecords (prepare initial)
open PromiseDictionaryNative (Observer Guaranteed)

def context (p : Program) (h : Store) (i : ObjectId) : Context :=
  ⟨h,(initial p.source.locals).env,i,false⟩

def withAliases (ctx : Context) (a b : V) : Context :=
  {ctx with env:=("rejectedEntry",b)::("fulfilledEntry",a)::ctx.env}

def capture (ctx : Context) (save : Bool) : Option Context := do
  if !save then return ctx
  let a ← item ctx.heap ctx.result (key "fulfilled")
  let b ← item ctx.heap ctx.result (key "rejected")
  return withAliases ctx a b

inductive Saved (ctx : Context) : Bool → Context → Prop where
  | skip : Saved ctx false ctx
  | refs : item ctx.heap ctx.result (key "fulfilled") = some a →
      item ctx.heap ctx.result (key "rejected") = some b →
      Saved ctx true (withAliases ctx a b)

theorem captured {ctx save after} (ok : capture ctx save = some after) :
    Saved ctx save after := by
  cases save with
  | false => cases ok;exact .skip
  | true =>
    obtain ⟨a,left,ok⟩ := unpack ok
    obtain ⟨b,right,ok⟩ := unpack ok
    cases ok
    exact .refs left right

def check (p : Program) (h : Store) (id : ObjectId) : Option Store := do
  let ctx := context p h id
  guard (passes ctx none p.tests)
  let active ← capture ctx p.aliases
  run active p.probes

structure Completed (p : Program) (h : Store) (id : ObjectId) (t : Store) : Prop where
  prototypes : Checked (context p h id) none p.tests
  effects : ∃ active, Saved (context p h id) p.aliases active ∧ Tested active p.probes t

theorem completed {p h id t} (ok : check p h id = some t) : Completed p h id t := by
  obtain ⟨_,assertions,ok⟩ := unpack ok
  obtain ⟨active,names,executed⟩ := unpack ok
  exact ⟨checked (guarded assertions),active,captured names,tested executed⟩

def watch (p : Program) : Observer := fun h r =>
  match r with
  | .fulfilled (.object id) => (check p h id).isSome
  | _ => false

def verify (p : Program) : Bool :=
  (prepare p.source).any fun x => PromiseDictionaryNative.verify p.op x true (watch p)

def Passed (p : Program) : Prop :=
  ∃ x, prepare p.source = some x ∧ PromiseDictionaryNative.Passed p.op x true (watch p) ∧
    ∃ (t : PromiseDictionaryNative.Machine) (id : ObjectId) (final : Store), Guaranteed t.log ∧
      t.jobs.queue = [] ∧ t.jobs.unhandled = [] ∧ t.checks = [.fulfilled (.object id)] ∧
      Completed p t.log.active.heap id final ∧ t.reports = [PromiseDictionaryNative.success]

theorem observed {p : Program} {h r} (ok : watch p h r = true) :
    ∃ id t, r = .fulfilled (.object id) ∧ Completed p h id t := by
  cases r with
  | rejected _ => cases ok
  | fulfilled v =>
    cases v with
    | object id =>
      change (check p h id).isSome = true at ok
      cases done : check p h id with
      | none => rw [done] at ok;cases ok
      | some t => exact ⟨id,t,rfl,completed done⟩
    | _ => cases ok

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  unfold verify at ok
  cases src : prepare p.source with
  | none => rw [src] at ok;cases ok
  | some x =>
    rw [src,Option.any_some] at ok
    have executed := PromiseDictionaryNative.verified ok
    obtain ⟨t,r,state,idle,handled,record,same,reports⟩ := PromiseDictionaryNative.observed executed
    obtain ⟨id,final,rfl,tests⟩ := observed same
    exact ⟨x,src,executed,t,id,final,state,idle,handled,record,tests,reports⟩

end JsProof.Test262.PromiseDictionaryProperties

import JModelIteratorClassFieldClose
import JModelIteratorClassFieldPrepare
import JModelIteratorInputsReceive

/-!
The receiver field is read on each side of the call. Only the expected exception constructor with a valid post-call heap satisfies the assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorClassFields
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root data localValue)
open IteratorPlan (Method staticRead)
open GeneratorMeta (V key)
open Iteration.Guard (Context Limit)
open Iteration.Helper (Request)
open IteratorTrace (Response required expose)
variable {ops : Hooks Cell} {cx : Context Cell} {m : Method} {k : Option Limit}
  {r : Record} {self arg : V} {seed : Option V} {fuel : Nat} {h t : Memory}
  {result : Objects.Completion V} {i : ObjectId}
open IteratorClosure (Field closedKey on inspect)
open IteratorConsumerVM (static_prototype)
open IteratorLimits (construct construct_eq)
variable {f : Option Field} {c j : ObjectId} {call : Calls Cell} {v : V} {b : Option Bool}
open IteratorClosure (Test)

def checkField (i : ObjectId) (b : Option Bool) : Code Memory Unit :=
  .read fun h => insist (inspect h i b) (.done ())

theorem field_iff (plain : Plain call) :
    Ends (checkField i b) h () t ↔ IteratorClosure.Inspected call h i b ∧ h = t := by
  rw [checkField,relation,Flow.Runs.read_iff,← relation,AsyncMachine.checked,inspect_iff plain,
    read_iff,relation,Flow.Runs.done_iff,and_iff_right rfl]

def exception (c : ObjectId) : Objects.Completion V → Code Memory Unit
  | .throwValue (.object err) => .read fun h =>
    insist (!(data h).invalid) <|
      insist (decide (staticRead h err (key "constructor") = some (.object c))) (.done ())
  | _ => .blocked "expected the declared exception"

theorem exception_iff (plain : Plain call) :
    Ends (exception c result) h () t ↔
      ∃ err, result = .throwValue (.object err) ∧ (data h).invalid = false ∧
        IteratorApply.Read call h err (key "constructor") (.object c) ∧ h = t := by
  cases result with
  | throwValue v =>
    cases v with
    | object id =>
      rw [exception,relation,Flow.Runs.read_iff,← relation,AsyncMachine.checked,Bool.not_eq_true',
        AsyncMachine.checked,decide_eq_true_iff,static_iff plain (by intro eq; cases eq),
        relation,Flow.Runs.done_iff,and_iff_right rfl]
      exact ⟨fun h => ⟨id,rfl,h⟩,fun ⟨_,e,h⟩ => by cases e; exact h⟩
    | _ => exact ⟨fun x => (by cases relation.mp x),fun ⟨_,e,_⟩ => by cases e⟩
  | _ => exact ⟨fun x => (by cases relation.mp x),fun ⟨_,e,_⟩ => by cases e⟩

def run (cx : Context Cell) (q : Test) (i c : ObjectId) (arg : V) (seed : Option V) :=
  (checkField i q.before).bind fun _ =>
  (IteratorInputVM.slot i q.method).bind fun _ =>
  (IteratorApply.dispatch cx 4 q.method (.object i) arg seed).bind fun exit =>
  (exception c exit).bind fun _ => checkField i q.after

theorem run_iff {q : Test} (plain : Plain cx.hooks.call) :
    Ends (run cx q i c arg seed) h () t ↔ IteratorClosure.Observed cx q h i c arg seed t := by
  rw [run,AsyncMachine.bind]
  constructor
  · rintro ⟨_,_,read,rest⟩
    obtain ⟨before,rfl⟩ := (field_iff (call:=cx.hooks.call) plain).mp read
    obtain ⟨_,_,method,rest⟩ := AsyncMachine.bind.mp rest
    obtain ⟨access,rfl⟩ := IteratorInputVM.slot_get cx.hooks.call method
    obtain ⟨exit,u,called,rest⟩ := AsyncMachine.bind.mp rest
    obtain ⟨_,_,caught,check⟩ := AsyncMachine.bind.mp rest
    obtain ⟨err,rfl,clean,ctor,rfl⟩ := (exception_iff (call:=cx.hooks.call) plain).mp caught
    obtain ⟨after,rfl⟩ := (field_iff (call:=cx.hooks.call) plain).mp check
    exact ⟨before,IteratorApply.read_iff.mp access,err,IteratorApply.dispatch_iff.mp called,clean,
      IteratorApply.read_iff.mp ctor,after⟩
  · rintro ⟨before,method,err,called,clean,ctor,after⟩
    exact ⟨(),h,(field_iff (call:=cx.hooks.call) plain).mpr ⟨before,rfl⟩,AsyncMachine.bind.mpr ⟨(),h,
      IteratorInputVM.slot_iff.mpr ⟨(static_iff (call:=cx.hooks.call) (v:=.object q.method.id) plain (by intro eq; cases eq)).mpr
        (IteratorApply.read_iff.mpr method),rfl⟩,AsyncMachine.bind.mpr ⟨_,t,
      IteratorApply.dispatch_iff.mpr called,AsyncMachine.bind.mpr ⟨(),t,
      (exception_iff (call:=cx.hooks.call) plain).mpr ⟨err,rfl,clean,IteratorApply.read_iff.mpr ctor,rfl⟩,
      (field_iff (call:=cx.hooks.call) plain).mpr ⟨after,rfl⟩⟩⟩⟩⟩

end JsProof.JSCert.Registered.IteratorClassFields

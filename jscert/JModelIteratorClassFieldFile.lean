import JModelIteratorClassFieldRun
import JModelSeries

/-!
The setup, closure invocation and exception checks belong to one plan. The concrete getter proof removes the extra premise needed by the generic method projection.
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
open IteratorClosure (Program realm)

def plan (p : IteratorClosure.Program) : Code Memory Unit :=
  fetch (IteratorPlan.initial.extra.errors.lookup p.expected) fun ctor =>
    (prepare p.field).bind fun i =>
      run (IteratorClosure.context i p.next p.fn p.field) p.test i ctor p.fn.value none

def Complete (p : IteratorClosure.Program) := ∃ t, Ends (plan p) realm () t

theorem complete_iff {p : IteratorClosure.Program} :
    IteratorClosure.Verified p ↔ Complete p := by
  constructor
  · rintro ⟨ctor,i,h,t,expected,ready,used⟩
    refine ⟨t,?_⟩
    rw [plan,expected]
    exact AsyncMachine.bind.mpr ⟨i,h,prepared_iff.mpr ready,
      (run_iff (cx:=IteratorClosure.context i p.next p.fn p.field) (eager _ _ _ _)).mpr used⟩
  · rintro ⟨t,ran⟩
    rw [plan] at ran
    cases entry : IteratorPlan.initial.extra.errors.lookup p.expected with
    | none => rw [entry] at ran; cases relation.mp ran
    | some ctor =>
      rw [entry] at ran
      obtain ⟨i,h,boot,used⟩ := AsyncMachine.bind.mp ran
      exact ⟨ctor,i,h,t,entry,prepared_iff.mp boot,
        (run_iff (cx:=IteratorClosure.context i p.next p.fn p.field) (eager _ _ _ _)).mp used⟩

theorem file {W Q R : Type} {sys : Flow.System W Q R} {w : W} {src : String} {strict : Bool} :
    IteratorClosure.Pass strict src ↔
      Accepted sys w IteratorClosure.lexAll IteratorClosure.parse strict src Complete :=
  Series.file fun _ => complete_iff

end JsProof.JSCert.Registered.IteratorClassFields

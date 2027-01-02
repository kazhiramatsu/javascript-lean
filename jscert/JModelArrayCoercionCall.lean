import JModelArrayCoercionMethods

/-!
Select a method by the read at the actual call site. Preserve the
same receiver across all four edits, join, and borrowed toString.
The projection keeps the exact work bound of the original scheduler.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayConversionVM
open Objects Test262
open Test262.GeneratorMeta (V)
open Test262.ArrayCoercion (Memory Reply Goal inert dispatch joinOps chars Called)
open ArrayLengthVM (Run run_iff)
open Flow.Linear (machine effect effect_of_implements)
variable {h t : Memory} {i : ObjectId} {g : Goal} {out : Reply} {sep : V}

def enterMethod (i : ObjectId) : Goal → Job V
  | .ends op => Flow.EditSchedule.invoke edits ⟨.ends op,.object i,[]⟩ 16
  | .join sep => join i sep
  | .text => Flow.JoinDispatch.stringify route dispatch (.object i)

theorem execution (i : ObjectId) (g : Goal) (h : Memory) :
    effect (enterMethod i g) h = g.run h i := by
  cases g with
  | ends m => exact effect_of_implements (Flow.EditSchedule.invoke_iff edits_ok _ _) h
  | join sep => exact effect_of_implements (joined i sep) h
  | text => exact effect_of_implements (Flow.JoinDispatch.stringify_iff route_ok _) h

theorem result_iff : Run (enterMethod i g) h out ↔ g.Evaluated h i out := by
  rw [run_iff,execution]
  cases g with
  | ends => exact ArrayUpdate.invoke_iff
  | text => exact ArrayJoin.stringify_iff
  | join sep =>
    refine ⟨ArrayCoercion.joined,?_⟩
    rintro ⟨raw,n,ran,room,rfl⟩
    rw [Goal.run,ArrayCoercion.join,ArrayJoin.invoke_iff.mpr ⟨n,ran,room⟩]
    rfl

def call (i : ObjectId) (g : Goal) : Job V :=
  (method i g.field g.fn).bind fun _ => enterMethod i g

theorem called_iff : Run (call i g) h out ↔ Called h i g out := by
  rw [call,Run,Flow.VM.execution_iff,Flow.Runs.bind_iff,Called,object_method,← result_iff]
  constructor
  · rintro ⟨⟨⟩,u,load,go⟩
    obtain ⟨exactField,rfl⟩ := method_iff.mp load
    exact ⟨⟨exactField,rfl⟩,Flow.VM.execution_iff.mpr go⟩
  · rintro ⟨info,go⟩
    exact ⟨(),_,method_iff.mpr info,Flow.VM.execution_iff.mp go⟩

theorem call_iff : ArrayCoercion.call h i g = some out ↔ Run (call i g) h out := by
  refine ⟨fun r => called_iff.mpr (ArrayCoercion.called r),?_⟩
  intro run
  obtain ⟨observed,evaluated⟩ := called_iff.mp run
  have matched := (object_method.mp observed).1
  rw [ArrayCoercion.call,matched,decide_eq_true (Eq.refl _)]
  have actual := run_iff.mp (result_iff.mpr evaluated)
  rw [execution] at actual
  exact actual

theorem delegated (ran : Run (call i .text) h out)
    (present : ArrayLengthVM.Read inert h i ArrayJoin.joinKey (.object i) h.nodes.length
      (.normal (.object ArrayCoercion.joinFn),h)) :
    Run (call i (.join .undef)) h out ∧
    ∃ raw, Run (Flow.JoinSchedule.invoke joinMethods (.object i) .undef 16) h raw ∧
      raw.map chars = out := by
  have atJoin := ArrayLengthVM.read_iff.mp present
  have steps := ArrayCoercion.dispatch_join atJoin (called_iff.mp ran).2
  obtain ⟨raw,n,visit,bound,eq⟩ := steps
  exact ⟨called_iff.mpr ⟨atJoin,raw,n,visit,bound,eq⟩,raw,
    (Flow.JoinSchedule.trace join_ok).mpr ⟨n,visit,bound⟩,eq⟩

end JsProof.JSCert.Registered.ArrayConversionVM

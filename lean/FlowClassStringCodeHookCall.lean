import FlowClassStringCodeUnitsFile
import FlowClassStringOrderMethods
import FlowClassStringCodeCatch
import Test262StringCodeHooks

/-! Execute a character projection through the installed conversion hooks. An abrupt left conversion also determines an unsigned shift for every eventual choice of numeric arithmetic. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCodeHooks.HookFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open StringScripts (World State getter)
open StringScripts.StringFlow (Code V)
open StringCodes.CodesFlow (resolve resolve_iff inputs_iff convert walk_runs)
open StringCalls.ArgumentFlow (input)
open StringSplitOrder (Methods ops)
open StringSplitOrder.OrderFlow (source source_iff methods models)
open Values (Text Datum)

def projection (ms : Methods) (name : String) (i : Nat) (expected : Datum) : Code Unit :=
  (resolve .units).bind fun _ =>
  (Flow.Events.compile input (inputs name)).bind fun vs =>
  (convert (methods ms) (ops ms) .units [] vs).bind fun
  | .text s =>
    (StringCalls.CallFlow.link (StringCodeUnits.link i) (.primitive (.text s))).bind fun d =>
    expectTrue (Harness.strict d expected)
  | _ => .blocked "the projection itself threw"

theorem projection_iff {ms name i expected h t} :
    Runs machine (projection ms name i expected) h () t ↔ Projected ms h name i expected t := by
  rw [projection,Runs.bind_iff]
  constructor
  · rintro ⟨_,a,found,invoked⟩
    obtain ⟨vs,b,read,body⟩ := Runs.bind_iff.mp invoked
    obtain ⟨out,c,walk,tail⟩ := Runs.bind_iff.mp body
    cases out with
    | text s =>
      obtain ⟨d,_,value,test⟩ := Runs.bind_iff.mp tail
      obtain ⟨good,rfl⟩ := (Confirms.test ..).run.mp test
      have ran := (walk_runs (ops := ops ms) (models ms)).mp walk
      exact ⟨a,b,vs,s,c,d,resolve_iff.mp found,inputs_iff.mp read,ran,ran.success,
        StringCalls.CallFlow.link_iff.mp value,by rw [good];rfl⟩
    | _ => cases tail
  rintro ⟨a,b,vs,s,c,d,found,read,walk,_,value,eq⟩
  have yes {b : Bool} : (!b) = false → b = true := by cases b <;> intro ok <;> cases ok; rfl
  exact ⟨_,a,resolve_iff.mpr found,
    Runs.bind_iff.mpr ⟨vs,b,inputs_iff.mpr read,
      Runs.bind_iff.mpr ⟨.text s,c,(walk_runs (ops := ops ms) (models ms)).mpr walk,
        Runs.bind_iff.mpr ⟨d,t,StringCalls.CallFlow.link_iff.mpr value,
          (Confirms.test ..).run.mpr ⟨yes eq,rfl⟩⟩⟩⟩⟩

def caught : Caught → Code Unit
  | .text s => expectTrue (Harness.strict (.text s) (.text s))
  | .typeError => MethodFacts.HandlerFlow.catches (.native true)

theorem caught_iff {want h t} :
    Runs machine (caught want) h () t ↔ want.test ∧ t = h := by
  cases want with
  | typeError => exact MethodFacts.HandlerFlow.catches_iff (handler := .native true)
  | text s =>
    rw [caught,(Confirms.test ..).run,Caught.test]
    cases Harness.strict (.text s) (.text s)
    · constructor <;> rintro ⟨no,_⟩ <;> cases no
    exact ⟨fun hit => ⟨rfl,hit.2⟩,fun hit => ⟨rfl,hit.2⟩⟩

def shiftedPlan (ms : Methods) (v : V) (want : Caught) : Code Unit :=
  (Flow.Coercion.run (methods ms) (ops ms).toPrimitive (some .number) v).bind fun result =>
    (expectTrue (decide (result = want.result))).bind fun _ => caught want

theorem shifted_iff {ms v want h t} :
    Runs machine (shiftedPlan ms v want) h () t ↔ Shifted ms h v want t := by
  rw [shiftedPlan,Runs.bind_iff]
  constructor
  · rintro ⟨result,u,run,handler⟩
    obtain ⟨_,_,check,body⟩ := Runs.bind_iff.mp handler
    obtain ⟨eq,rfl⟩ := (Confirms.test ..).run.mp check
    obtain ⟨seen,rfl⟩ := caught_iff.mp body
    cases of_decide_eq_true eq
    have failed := (Flow.Coercion.converts (models ms)).mp run
    refine ⟨failed,seen,?_⟩
    cases want with
    | text => exact fun _ _ => .leftThrow (.thrown failed)
    | typeError => exact fun _ _ => .leftError (.failed failed)
  rintro ⟨failed,expected,_⟩
  exact ⟨_,t,(Flow.Coercion.converts (models ms)).mpr failed,
    Runs.bind_iff.mpr ⟨_,_,(Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩,
      caught_iff.mpr ⟨expected,rfl⟩⟩⟩

end JsProof.Test262.StringCodeHooks.HookFlow

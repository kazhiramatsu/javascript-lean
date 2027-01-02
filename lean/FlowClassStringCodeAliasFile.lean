import FlowClassStringCodeAliasTraits
import FlowClassStringCodeCatch

/-! Use the captured function after the deletion. Evaluate constructor arguments before rejecting a nonconstructor and dispatching the handler in the same realm. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCodeAlias.AliasFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open StringScripts (World State getter)
open StringScripts.StringFlow (Code V get get_effect)
open StringCodes (Method)
open StringCodes.CodesFlow (resolve resolve_iff reference reference_iff inputs_iff applyMethod apply_iff)
open StringCalls.ArgumentFlow (input)
open PrimitiveHome (key)
open Values (Text)

open MethodFacts.HandlerFlow (catches catches_iff)

def invoke (m : Method) (name : String) (args : List StringCalls.Input) (s : Text) : Code Unit :=
  (capture m name).bind fun _ =>
    (applyMethod ⟨m,args⟩).bind fun
    | .text actual => expectTrue (decide (actual = s))
    | _ => .blocked "alias call failed"

theorem invoke_iff {m name args s t} :
    Runs machine (invoke m name args s) initial () t ↔
      Saved m name ∧ StringCodes.Dispatched (after m name) ⟨m,args⟩ (.text s,t) := by
  rw [invoke,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,start,called⟩
    obtain ⟨saved,rfl⟩ := capture_iff.mp start
    obtain ⟨out,u,ran,test⟩ := Runs.bind_iff.mp called
    cases out with
    | text actual =>
      obtain ⟨eq,rfl⟩ := (Confirms.test ..).run.mp test
      cases of_decide_eq_true eq
      exact ⟨saved,apply_iff.mp ran⟩
    | _ => cases test
  rintro ⟨ok,called⟩
  exact ⟨_,_,capture_iff.mpr ⟨ok,rfl⟩,Runs.bind_iff.mpr
    ⟨.text s,t,apply_iff.mpr called,(Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩⟩⟩

def construct (m : Method) (name : String) (args : List StringCalls.Input) :
    Code (Objects.Completion Unit) :=
  (capture m name).bind fun _ =>
    (Flow.Events.compile input args).bind fun _ =>
    if Constructors.isConstructor (methodValue m)
    then .blocked "unexpected constructor" else .done .typeError

theorem construct_iff {m name args t} :
    Runs machine (construct m name args) initial .typeError t ↔
      EvaluatedNew m name args .typeError t := by
  rw [construct,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,start,called⟩
    obtain ⟨saved,rfl⟩ := capture_iff.mp start
    obtain ⟨_,_,run,result⟩ := Runs.bind_iff.mp called
    cases result
    exact .rejects saved (inputs_iff.mp run) (Constructors.method_not_constructor _)
  intro actual
  cases actual with
  | rejects got ready _ => exact ⟨_,_,capture_iff.mpr ⟨got,rfl⟩,
        Runs.bind_iff.mpr ⟨_,_,inputs_iff.mpr ready,.done⟩⟩

def scriptPlan : Program → Code Unit
  | .metadata m tag n => traits m tag n
  | .call m name args s => invoke m name args s
  | .construct m name args handler => (construct m name args).bind fun
    | .typeError => catches handler
    | _ => .blocked "expected a TypeError"

def Complete (p : Program) : Prop :=
  ∃ t, Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (scriptPlan p) initial) (Flow.VM.start (.done ()) t)

theorem complete_iff {p} : Complete p ↔ Verified p := by
  constructor
  · rintro ⟨t,exec⟩
    have ran := Flow.VM.execution_iff.mp exec
    cases p with
    | metadata => exact .traits (traits_iff.mp ran).1
    | call =>
      obtain ⟨saved,done⟩ := invoke_iff.mp ran
      exact .called saved done
    | construct =>
      obtain ⟨out,_,new,handler⟩ := Runs.bind_iff.mp ran
      cases out with
      | typeError => exact .caught (construct_iff.mp new) (catches_iff.mp handler).1
      | _ => cases handler
  intro verified
  cases verified with
  | traits facts => exact ⟨_,Flow.VM.execution_iff.mpr (traits_iff.mpr ⟨facts,rfl⟩)⟩
  | called saved done =>
    exact ⟨_,Flow.VM.execution_iff.mpr (invoke_iff.mpr ⟨saved,done⟩)⟩
  | caught new handler =>
    exact ⟨_,Flow.VM.execution_iff.mpr (Runs.bind_iff.mpr
      ⟨.typeError,_,construct_iff.mpr new,catches_iff.mpr ⟨handler,rfl⟩⟩)⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ StringCodeAlias.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.StringCodeAlias.AliasFlow

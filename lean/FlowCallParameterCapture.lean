import FlowParameterScopeRun
import Test262CallParameter

/-!
Resolve a probe in the projected parameter or body chain. Only global
destinations are supported. The writes go back to the script record,
leaving the four other records intact.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.CallParameterComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open ParameterScope (Store Cell Region parameters variables globals)
open ParameterScopeComposition (dispatch dispatch_eq read read_eq put put_eq assign assign_eq
  resolve resolve_eq invoke invoke_eq deliver deliver_eq save save_eq mapped on_store)
open Values (Datum Text)
open CallParameter (Form Activation Output firstName lastName route initializer seed slot interval)
open CallParameter.Rest (remainder first finalState)
variable {s t : Store} {x y : Activation} {v w : Datum} {form : Form}
  {early request : Bool}

def capture (body : Bool) (name : String) : Code Store Unit :=
  (resolve name (route body)).bind fun
    | .global => save (initializer name) (route body)
    | _ => .blocked "local probe"

def saveAt (body : Bool) (name : String) : Code Activation Unit :=
  .read fun a => (isolate a.project (capture body name)).bind fun pair =>
    .write {a with script := pair.2.global} (.done ())

theorem saveAt_eq (body name a) :
    store (saveAt body name) a = CallParameter.saveAt a body name := by
  rw [saveAt,store_read,store_bind,isolate_eq,store_effect,capture,store_bind,resolve_eq,
    CallParameter.saveAt]
  cases a.project.resolve name (route body) with
  | none => rfl
  | some r =>
    cases r with
    | global =>
      dsimp only [Bind.bind,Option.bind,Option.map]
      rw [save_eq]
      cases (initializer name).save a.project (route body) <;> rfl
    | _ => rfl

theorem captured {body name} (ok : Trace (saveAt body name) x () y) :
    y.callee = x.callee ∧ y.params = x.params ∧ y.varEnv = x.varEnv ∧
    y.lexical = x.lexical ∧
    y.project.read name globals = some ((initializer name).cell (route body)) := by
  rw [Trace,store_trace,saveAt_eq] at ok
  exact CallParameter.save_keeps ok

def initializeSlot (name dst : String) : Code Activation Unit :=
  .read fun a => fetch (Defaults.lookup name a.params) fun
    | some _ => .blocked "formal already initialized"
    | none => (saveAt false dst).bind fun _ => .read fun t =>
      .write {t with params := (name,some ((initializer dst).cell parameters))::t.params}
        (.done ())

theorem initializeSlot_eq (name dst a) :
    store (initializeSlot name dst) a = CallParameter.initializeSlot a name dst := by
  rw [initializeSlot,store_read,store_fetch,CallParameter.initializeSlot]
  cases Defaults.lookup name a.params with
  | none => rfl
  | some slot =>
    cases slot with
    | some => rfl
    | none =>
      dsimp only [Bind.bind,Option.bind]
      rw [store_then,saveAt_eq]
      apply continue_eq; intro t; rfl

def before (early : Bool) : Code Activation Unit :=
  if early then initializeSlot "_" (firstName early) else .done ()

theorem before_eq (early v) :
    store (before early) (seed early v) = CallParameter.before early v := by
  cases early with
  | true => exact initializeSlot_eq ..
  | false => rfl

def bindEval (v : Datum) : Code Activation Unit :=
  .read fun a =>
  .write {a with callee := ("x",some (.value .undef)) :: a.callee} <|
  .read fun declared =>
  .write {declared with callee := ("x",some (.value v)) :: declared.callee} (.done ())

theorem bindEval_eq (a v) : store (bindEval v) a = some (CallParameter.bindEval a v) := rfl

def install (early : Bool) (v : Datum) : Code Activation Unit :=
  (bindEval v).bind fun _ =>
    initializeSlot (slot early) (if early then lastName early else firstName early)

theorem install_eq (early v a) :
    store (install early v) a = CallParameter.installRest early a v := by
  rw [install,store_then,bindEval_eq]
  exact initializeSlot_eq ..

def body (early : Bool) : Code Activation Unit :=
  if early then .done () else saveAt true (lastName early)

theorem body_eq (early a) :
    store (body early) a = CallParameter.captureBody early a := by
  cases early with
  | true => rfl
  | false => exact saveAt_eq ..

end JsProof.Test262.CallParameterComposition

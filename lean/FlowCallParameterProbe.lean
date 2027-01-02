import FlowCallParameterCapture

/-!
A saved probe locates its original name at invocation time. Thus even
the closure created before direct eval reads the new callee binding.
The caller's separate script binding has its old value.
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
abbrev Iter := Destructuring.State
variable {i j : Iter} {out : Output} {outer inner : Datum}

def call (name : String) : Code Store Datum :=
  (read name globals).bind fun
    | .function f => invoke f
    | _ => .blocked "expected a probe"

theorem call_eq (name a) :
    effect (call name) (Activation.project a) =
      (CallParameter.invoke a name).map fun v => (v,a.project) := by
  rw [call,sequence,read_eq,CallParameter.invoke]
  cases a.project.read name globals with
  | none => rfl
  | some cell =>
    cases cell with
    | value => rfl
    | function => exact invoke_eq ..

theorem live (v w : Datum) :
    ∃ a b, Trace (before true) (seed true v) () a ∧
      Trace (call "probe1") a.project v a.project ∧
      Trace (bindEval w) a () b ∧ b.script = a.script ∧ b.params = a.params ∧
      Trace (call "probe1") b.project w b.project := by
  obtain ⟨a,init,av,bw,script,params⟩ := CallParameter.added v w
  refine ⟨a,CallParameter.bindEval a w,?_,?_,?_,script,params,?_⟩
  · rw [Trace,store_trace,before_eq,init]
  · rw [Trace,trace_iff,call_eq,av];rfl
  · rw [Trace,store_trace,bindEval_eq]
  · rw [Trace,trace_iff,call_eq,bw];rfl

def probes (early : Bool) (it : Iter) : Code Store Output :=
  (read "x" globals).bind fun
    | .function _ => .blocked "script x is not a value"
    | .value old => (call (firstName early)).bind fun firstProbe =>
      (call (lastName early)).bind fun lastProbe =>
      .done ⟨old,firstProbe,lastProbe,it⟩

theorem probes_eq (early it a) :
    effect (probes early it) (Activation.project a) =
      (CallParameter.returnToScript early a it).map fun value => (value,a.project) := by
  rw [probes,sequence,read_eq,CallParameter.returnToScript]
  cases a.project.read "x" globals with
  | none => rfl
  | some cell =>
    cases cell with
    | function => rfl
    | value old =>
      dsimp only [Option.map,Bind.bind,Option.bind]
      rw [sequence,call_eq]
      cases CallParameter.invoke a (firstName early) with
      | none => rfl
      | some v =>
        dsimp only [Option.map,Bind.bind,Option.bind]
        rw [sequence,call_eq]
        cases CallParameter.invoke a (lastName early) <;> rfl

def finish (f : Form) (early : Bool) (inner : Datum) (request : Bool)
    (a : Activation) : Code Iter Output :=
  (isolate a (install early inner)).bind fun p =>
  (isolate p.2.project (deliver f.target.status request)).bind fun _ =>
  (isolate p.2 (body early)).bind fun q =>
  .read fun it => (isolate q.2.project (probes early it)).bind fun value => .done value.1

theorem finish_eq (f early inner request a it) :
    effect (finish f early inner request a) it =
      ((do
        let p ← CallParameter.installRest early a inner
        let _ ← ParameterScope.deliver f.target.status request p.project
        let q ← CallParameter.captureBody early p
        CallParameter.returnToScript early q it) : Option Output).map fun r => (r,it) := by
  rw [finish,sequence,isolate_eq,store_effect,install_eq]
  cases CallParameter.installRest early a inner with
  | none => rfl
  | some p =>
    dsimp only [Bind.bind,Option.bind,Option.map]
    rw [sequence,isolate_eq,store_effect,deliver_eq]
    cases ParameterScope.deliver f.target.status request p.project with
    | none => rfl
    | some =>
      dsimp only [Bind.bind,Option.bind,Option.map]
      rw [sequence,isolate_eq,store_effect,body_eq]
      cases CallParameter.captureBody early p with
      | none => rfl
      | some q =>
        dsimp only [Bind.bind,Option.bind,Option.map]
        rw [effect,sequence,isolate_eq,probes_eq]
        cases CallParameter.returnToScript early q it <;> rfl

end JsProof.Test262.CallParameterComposition

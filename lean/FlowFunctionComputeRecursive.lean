import FlowFunctionComputeCall

/-!
The callable identity comes from ordinary allocation. Only externally
bound functions publish a result through the outer variable object.
The recursive evaluator runs with the exact budget from the syntax.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionComputeComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Object ObjectId Heap)
open Values (Number Text)
open GeneratorMeta (V num key str flag)
open FunctionReturn (Frame enter)
open FunctionResolution (string)
open FunctionResolutionComposition (CasePlan view view_iff after next peeking accessing fetching seeing some_bind)
open FunctionCompute (Agrees)
open FunctionCompute.Recursive (Form Closure Answer point smaller finish prepare exactAt target)
variable {A B S W : Type} {p : FunctionCompute.Program} {strict : Bool} {form : Form}

open FunctionCompute.Recursive (Definition report)
open FunctionNewComposition (ordinary ordinary_eq)
open FunctionResolutionComposition (read read_eq write write_eq)

def allocate (strict : Bool) (form : Form) : Code Object Closure :=
  (isolate FunctionNew.start (ordinary form.name 1)).bind fun r =>
    if form = .inline then .done ⟨strict,form,r.1,[]⟩
    else
      .write (VariableGlobal.store "__func" (.object r.1)) <| .read fun g =>
        .write (FunctionAlias.Copy.createGlobal g "fact_of_3" .undef)
          (.done ⟨strict,form,r.1,[("__func",.object r.1)]⟩)

theorem allocate_eq (strict form) : effect (allocate strict form) {} =
    some ((prepare strict form).closure,(prepare strict form).globals) := by
  cases form <;> rfl

def publish (form : Form) (v : V) : Code Object (List V) :=
  if form = .inline then .read fun g =>
    insist (VariableGlobal.value g (.name "f")).isNone (.done [str "undefined",v])
  else
    (write (.name "fact_of_3") v).bind fun _ =>
      (read (.name "fact_of_3")).bind fun x => .done [x]

theorem publish_eq (form v) (d : Definition) :
    view (publish form v) d.globals = report d form v := by
  rw [publish,report]
  by_cases h : form = .inline
  · rw [ite_eq_left h,ite_eq_left h,view,effect]
    cases (VariableGlobal.value d.globals (.name "f")).isNone <;> rfl
  rw [ite_eq_right h,ite_eq_right h,next,write_eq]
  apply continue_eq; intro g
  rw [peeking (read_eq ..)];rfl

def factorial (strict : Bool) (form : Form) (depth : Nat) : Code Object (List V) :=
  insist (exactAt form.stopping depth) <|
    (allocate strict form).bind fun c =>
      let x := target form depth
      (localRun (c.activation x) (call c (depth+1) x)).bind fun r =>
        publish form (point r.value)

theorem factorial_eq (strict form depth) : view (factorial strict form depth) {} =
    FunctionCompute.Recursive.eval strict form depth := by
  rw [factorial,FunctionCompute.Recursive.eval]
  cases exact : exactAt form.stopping depth with
  | false => rfl
  | true =>
    rw [insist,ite_eq_left rfl,after,allocate_eq,some_bind,
      FunctionCompute.Recursive.enabled rfl,some_bind]
    dsimp only
    rw [peeking (local_eq ..),call_eq]
    apply continue_eq;intro r
    exact publish_eq ..

end JsProof.Test262.FunctionComputeComposition

import FlowFunctionComputeRecursive
import FlowFunctionComputeFields
import FlowFunctionResolutionLast

/-!
The cases use the actual activation, global object or heap as state.
Evaluation and the ordered assertion list are independently composable.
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

open FunctionCompute (Program)
open FunctionCompute.Inline (Shape)

def inlinePlan (strict : Bool) (shape : Shape) : CasePlan (List V) :=
  ⟨Object,VariableGlobal.global "x",inlineCall strict shape⟩

def run (strict : Bool) : FunctionCompute.Program → CasePlan (List V)
  | .identity x .. => inlinePlan strict (.identity x)
  | .coerce x s .. => inlinePlan strict (.coerce x s)
  | .join a sep b .. => inlinePlan strict (.join a sep b)
  | .factorial form d _ => ⟨Object,{},factorial strict form d⟩
  | .literal s .. =>
      ⟨FunctionReturn.World,FunctionResolution.installed strict "__func" (string s),
        measured 0 (FunctionResolutionComposition.call "__func")⟩
  | .increment x .. => ⟨Frame,enter strict ["arg"] [num x],measured 1 (back increment "arg")⟩
  | .nested x y z .. =>
      ⟨Frame,entered strict (num x) (num y) (num z),measured 3 (back update "arg1")⟩
  | .fields a b => ⟨Heap Unit,blank,pair strict a b⟩
  | .callback x m _ => ⟨Frame,argumentFrame strict (.object 5) (num x) (num m),
      (scale strict).bind fun y => .done [y]⟩

theorem run_eq (strict p) : (run strict p).view = FunctionCompute.execute strict p := by
  cases p with
  | identity | coerce | join => exact inline_eq ..
  | factorial => exact factorial_eq ..
  | literal =>
    rw [run,CasePlan.view,measured_eq,seeing (FunctionResolutionComposition.call_eq ..)];rfl
  | increment =>
    rw [run,CasePlan.view,measured_eq,back_eq,increment_eq];rfl
  | nested =>
    rw [run,CasePlan.view,measured_eq,back_eq,update_eq];rfl
  | fields => exact pair_eq ..
  | callback =>
    rw [run,CasePlan.view,collect _ (fun v => [v]),scale_eq];rfl

theorem run_iff {xs} :
    (∃ t, (run strict p).Trace xs t) ↔ FunctionCompute.execute strict p = some xs := by
  rw [view_iff,run_eq]

def compare : List V → List V → Code S Unit
  | [],[] => .done ()
  | x::xs,y::ys => insist (ObjectBox.strict x y) (compare xs ys)
  | _,_ => .blocked "wrong number of operands"

theorem compare_iff {xs ys} {s t : S} :
    Trace (compare xs ys) s () t ↔ Agrees xs ys ∧ s = t := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil =>
      rw [compare,done_iff]
      exact ⟨fun ok => ⟨.nil,ok.2⟩,fun ok => ⟨rfl,ok.2⟩⟩
    | cons =>
      constructor
      · intro no; cases trace_iff.mp no
      · intro no; cases no.1
  | cons x xs ih =>
    cases ys with
    | nil =>
      constructor
      · intro no; cases trace_iff.mp no
      · intro no; cases no.1
    | cons y ys =>
      rw [compare,Trace,Flow.VM.execution_iff,insist]
      cases h : ObjectBox.strict x y with
      | false =>
        constructor
        · intro no; cases runs_iff.mp no
        · intro no; cases h.symm.trans no.1.head.1
      | true =>
        rw [ite_eq_left rfl,← Flow.VM.execution_iff]
        exact ⟨fun ran => ⟨.value h (ih.mp ran).1,(ih.mp ran).2⟩,
          fun ok => ih.mpr ⟨ok.1.head.2,ok.2⟩⟩

end JsProof.Test262.FunctionComputeComposition

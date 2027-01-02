import FlowFunctionComputeFrame

/-!
A callback is selected by identity before entering a private parameter
scope. The outer multiplier resolves its second operand only once the
call has returned. Inline expressions publish through the global cell
while their private self-binding stays local.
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

open FunctionCompute.Parameters (dispatch multiply)
open FunctionCompute.Inline (Shape activate invoke)
open FunctionResolutionComposition (write write_eq read read_eq)

def value (x : Option V) : Code S V := fetch x .done

theorem value_eq (x : Option V) (s : S) : view (value x) s = x := by cases x <;> rfl

def callback (strict : Bool) (f x : V) : Code Frame V :=
  require (f = .object 5) <| localRun (enter strict ["arg"] [x])
    ((formal "arg").bind fun arg => value (LexicalInit.plusOne arg))

theorem callback_eq (strict f x s) :
    effect (callback strict f x) s = (dispatch strict f x).map fun v => (v,s) := by
  rw [callback,require_eq,dispatch]
  by_cases h : f = .object 5
  · rw [FunctionCompute.Recursive.enabled h,some_bind,some_bind,local_eq,peeking (formal_eq ..)]
    change ((some x >>= _) : Option V).map _ = _
    rw [some_bind,value_eq];rfl
  · rw [guard,ite_eq_right h];rfl

def argumentFrame (strict : Bool) (f x m : V) :=
  enter strict ["incrementator","arg","mult"] [f,x,m]

def scale (strict : Bool) : Code Frame V :=
  (formal "incrementator").bind fun f =>
  (formal "arg").bind fun x =>
  (callback strict f x).bind fun y =>
  (formal "mult").bind fun m => value (ObjectBox.times y m)

theorem scale_eq (strict f x m) :
    view (scale strict) (argumentFrame strict f x m) = multiply strict f x m := by
  rw [scale,multiply,argumentFrame,peeking (formal_eq ..)]
  apply continue_eq;intro inc
  rw [peeking (formal_eq ..)]
  apply continue_eq;intro arg
  rw [peeking (callback_eq ..)]
  apply continue_eq;intro y
  rw [peeking (formal_eq ..)]
  apply continue_eq;intro last
  exact value_eq ..

def operand : Shape → Code Frame V
  | .identity _ => formal "arg"
  | .coerce .. => (formal "arg").bind fun x =>
      .read fun f => value (ObjectBox.plus x (f.argument 1))
  | .join _ sep _ => .read fun f =>
      fetch (ObjectBox.plus (f.argument 0) (string sep)) fun x =>
      value (ObjectBox.plus x (f.argument 1))

theorem operand_eq (strict p) : view (operand p) (activate strict p) = invoke strict p := by
  cases p with
  | identity x => exact seeing (formal_eq ..)
  | coerce =>
    rw [operand,invoke,peeking (formal_eq ..)]
    apply continue_eq; intro x
    exact value_eq _ _
  | join =>
    rw [operand,invoke,view,effect]
    change view (fetch _ _) _ = _
    rw [fetching]
    apply continue_eq; intro x
    exact value_eq ..

def inlineCall (strict : Bool) (p : Shape) : Code Object (List V) :=
  (localRun (activate strict p) (operand p)).bind fun x =>
  (write (.name "x") x).bind fun _ => .read fun g =>
    insist (VariableGlobal.value g (.name "__func")).isNone <|
      (read (.name "x")).bind fun y => .done [y,str "undefined"]

theorem inline_eq (strict p) : view (inlineCall strict p) (VariableGlobal.global "x") =
    FunctionCompute.Inline.run strict p := by
  rw [inlineCall,peeking (local_eq ..),operand_eq,FunctionCompute.Inline.run]
  apply continue_eq;intro x
  rw [next,write_eq,FunctionCompute.Inline.publish]
  apply continue_eq;intro g
  rw [view,effect]
  cases (VariableGlobal.value g (.name "__func")).isNone with
  | false => rfl
  | true =>
    rw [insist,ite_eq_left rfl,FunctionCompute.Recursive.enabled rfl,some_bind]
    exact (peeking (read_eq ..) _).trans rfl

end JsProof.Test262.FunctionComputeComposition

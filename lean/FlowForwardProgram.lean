import FlowCallbackProgram
import ObjectApplyArguments

/-!
Function.prototype.call, Function.prototype.apply and Reflect.apply.
The expression evaluator has already computed every actual argument.
Only the list collection step can now evaluate a getter. Each such
step runs before the next one on the same receiver, and the target is
called with the exact list and the original this argument.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Forward
open Callback (Job)
open Callback.Algorithm (bind pure)
open Objects.Assign (indexKey lengthKey)
open Objects.ArraySearch (Offset toLength)
open Objects.FunctionDispatch.Effects (Method)

structure Reads (W Q : Type) where
  get : Nat → Key → Job W Q Val
  convert : Val → Job W Q Offset

structure Hooks (W Q : Type) where
  enabled : W → Nat → Bool
  provide : Nat → Job W Q (List Val)
  invoke : Nat → Val → List Val → Job W Q Val

variable {W Q : Type}

/-- An explicit budget is used only by clients comparing a bounded
reference implementation. The source evaluator uses the full length. -/
def walk (ops : Reads W Q) (i k : Nat) : Nat → Nat → Job W Q (List Val)
  | 0, _ => pure []
  | _+1, 0 => .blocked "argument list budget"
  | n+1, budget+1 =>
    bind (ops.get i (indexKey k)) fun x =>
      bind (walk ops i (k+1) n budget) fun xs => pure (x :: xs)

def size (ops : Reads W Q) (i : Nat) : Job W Q Offset :=
  bind (ops.get i lengthKey) ops.convert

def provide (ops : Reads W Q) (budget : Option Nat) (i : Nat) : Job W Q (List Val) :=
  bind (size ops i) fun len =>
    let n := toLength len
    walk ops i 0 n (budget.getD n)

abbrev Input := Objects.FunctionDispatch.Request

def collect (ops : Hooks W Q) : Input → Job W Q (List Val)
  | .call actuals => pure actuals
  | .apply (.primitive .null) | .apply (.primitive .undef) => pure []
  | .apply (.object i) => ops.provide i
  | .apply _ => Callback.Algorithm.stop .typeError

def run (ops : Hooks W Q) (arg : Val) (q : Input) : Val → Job W Q Val
  | .object i => .read fun s =>
    if ops.enabled s i then bind (collect ops q) (ops.invoke i arg)
    else Callback.Algorithm.stop .typeError
  | _ => Callback.Algorithm.stop .typeError

def applyWith (ops : Hooks W Q) (method : Method) (target arg array : Val) : Job W Q Val :=
  match method,array with
  | .reflect,.primitive _ | .reflect,.symbol _ => Callback.Algorithm.stop .typeError
  | _,_ => run ops arg (.apply array) target

end JsProof.Flow.Forward

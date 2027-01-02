import FlowFunctionReturnWorld

/-!
Capturing a function by its fresh identity. The optional helper resides
in the same registry and returns the earlier identity to the next call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionReturnComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Object ObjectId Heap Calls Key)
open Values (Text)
open GeneratorMeta (V num key str flag)
open FunctionReturn (World State Frame Closure Mode Env enter reject setup readAt putAt)
variable {A B : Type} {h t u : World} {i j : ObjectId} {x y : V}
  {strict : Bool} {p : FunctionReturn.Program}
open EvalBaseComposition (fresh fresh_eq Models Compiled)
open FunctionNew.Base (Body returned)
open FunctionNewComposition (ordinary ordinary_eq contains contains_eq)
variable {source : Body State} {impl : Compiled State}

open FunctionReturn.Capture (inner helper)

def capture (strict nested : Bool) (outer : Env) : Code World ObjectId :=
  (declare "__GUNC" (inner strict outer)).bind fun j =>
    if nested then declare "__HUNC" (helper strict outer j) else .done j

theorem capture_eq (strict nested outer h) :
    effect (capture strict nested outer) h =
      some (FunctionReturn.Capture.make h strict nested outer) := by
  cases nested <;> rfl

def selectId (i : ObjectId) (nested : Bool) : Code World ObjectId :=
  if nested then
    (invoke i []).bind fun
    | .object j => .done j
    | _ => .blocked "expected function"
  else .done i

theorem selectId_eq (i nested h) :
    effect (selectId i nested) h =
      (FunctionReturn.Capture.select h i nested).map (fun j => (j,h)) := by
  cases nested with
  | false => rfl
  | true =>
    rw [selectId,FunctionReturn.Capture.select,ite_eq_left rfl,ite_eq_left rfl]
    rw [access (invoke_eq ..)]
    cases FunctionReturn.invoke h i [] with
    | none => rfl
    | some v => cases v <;> rfl

def identity (strict nested : Bool) (outer : Env) (v : V) : Code World V :=
  (capture strict nested outer).bind fun i =>
    (selectId i nested).bind fun j => invoke j [v]

theorem identity_eq (strict nested outer v h) :
    answer (identity strict nested outer v) h =
      FunctionReturn.Capture.evaluate h strict nested outer v := by
  rw [identity,after,capture_eq,FunctionReturn.Capture.evaluate]
  rw [show ∀ {A B : Type} (v : A) (k : A → Option B), (some v >>= k) = k v from
    fun _ _ => rfl]
  dsimp only
  rw [peeking (selectId_eq ..)]
  apply continue_eq; intro i; exact seeing (invoke_eq ..)

theorem identity_result (strict nested outer v h) :
    Trace (identity strict nested outer v) h v
      (FunctionReturn.Capture.make h strict nested outer).2 := by
  obtain ⟨t,ran⟩ := answer_iff.mp
    ((identity_eq strict nested outer v h).trans (FunctionReturn.Capture.identity strict nested outer v h))
  have actual := ran
  obtain ⟨i,u,alloc,rest⟩ := bind_iff.mp actual
  rw [Trace,trace_iff,capture_eq,Option.some.injEq] at alloc
  obtain ⟨j,z,get,call⟩ := bind_iff.mp rest
  rw [Trace,trace_iff,selectId_eq] at get
  cases eq : FunctionReturn.Capture.select u i nested with
  | none => rw [eq] at get; cases get
  | some k =>
    rw [eq] at get
    cases get
    obtain ⟨_,_,_,_,rfl⟩ := called_iff.mp call
    rw [alloc]; exact ran

end JsProof.Test262.FunctionReturnComposition

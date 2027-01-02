import FlowFunctionResolutionInitializer

/-!
Resolve the self assignment before and after the function call. Missing
bindings are observed as ReferenceError and a successful write reaches
the explicit harness error. A separate call tests explicit and implicit
undefined at the return boundary.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionResolutionComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Object ObjectId Heap Key)
open Values (Text)
open GeneratorMeta (V num key str flag)
open FunctionReturn (World State Frame Env enter bodyAt)
open FunctionNew (Form base)
open FunctionResolution (Mode string)
open VariableGlobal (Reference value global)
open VariableHoist (populate)
variable {A B S : Type} {g t : Object} {h u : World} {i j : ObjectId} {x y : V}
  {strict : Bool} {p : FunctionResolution.Program}

open FunctionResolution.Effects (getX)
open ReturnFlowComposition (follow follow_eq invoke invoke_eq)
open EvalObject (put put_eq)
variable {a b : VariableHoist.Action} {body tail : Statement}

def conditional : Code Object Bool := .read fun g =>
  let probe := follow (self (key "x")) (.done (.thrown VariableHoist.failure))
  (isolate g probe).bind fun
  | (.thrown e,_) => .done (decide (e = VariableHoist.reference))
  | _ => .blocked "the probe must throw"

theorem conditional_eq (g) : effect conditional g =
    (FunctionResolution.Effects.conditional g).map (fun b => (b,g)) := by
  let tail : VariableHoist.Action := fun u => some (.thrown VariableHoist.failure,u)
  rw [conditional,effect,sequence,isolate_eq,
    follow_eq (self_eq (key "x")) (b := tail) (fun _ => rfl),FunctionResolution.Effects.conditional]
  dsimp only
  rcases BlockAbrupt.follow (VariableHoist.selfAssign (key "x")) tail g with _|⟨r,t⟩
  · rfl
  · cases r <;> rfl

def assignX (strict localX : Bool) :=
  if localX then localCall strict (flag true) else follow (setX strict (num 1)) returnX

theorem assignX_eq (strict localX g) : effect (assignX strict localX) g =
    (if localX then FunctionResolution.Effects.localCall strict (flag true)
      else BlockAbrupt.follow (FunctionResolution.Effects.setX strict (num 1))
        FunctionResolution.Effects.returnX) g := by
  rw [assignX]; split
  · exact localCall_eq ..
  · exact follow_eq (setX_eq strict _) returnX_eq _

def uncaptured (strict localX : Bool) : Code Object (List V) :=
  conditional.bind fun fault =>
    (initializeVar "__x" (assignX strict localX)).bind fun
    | .ok _ => (read (.name "__x")).bind fun v =>
      if localX then conditional.bind fun b => .done [flag fault,v,flag b]
      else (read (.name "x")).bind fun x => .done [flag fault,v,x]
    | _ => .blocked "call failed"

theorem uncaptured_eq (strict localX) : view (uncaptured strict localX) (global "__x") =
    FunctionResolution.Effects.uncaptured strict localX := by
  rw [uncaptured,peeking (conditional_eq ..),FunctionResolution.Effects.uncaptured]
  dsimp only
  apply continue_eq; intro fault
  rw [after,initializeVar_eq (assignX_eq strict localX)]
  apply continue_eq; rintro ⟨r,t⟩
  cases r with
  | ok _ =>
    dsimp only
    rw [peeking (read_eq ..)]; apply continue_eq; intro v
    split
    · rw [peeking (conditional_eq ..)];rfl
    · rw [peeking (read_eq ..)];rfl
  | error => rfl

def fall (strict bare : Bool) :=
  if bare then follow (setX strict (num 1)) (.done (.returned .undef))
  else setX strict (flag true)

theorem fall_eq (strict bare g) : effect (fall strict bare) g =
    (if bare then BlockAbrupt.follow (FunctionResolution.Effects.setX strict (num 1))
      (ReturnFlow.leave .undef) else FunctionResolution.Effects.setX strict (flag true)) g := by
  rw [fall]; split
  · exact follow_eq (setX_eq strict _) (fun _ => rfl) _
  · exact setX_eq ..

def complete (strict bare : Bool) : Code Object (List V) :=
  (invoke .undef (fall strict bare)).bind fun
  | .ok v => (read (.name "x")).bind fun x => .done [v,x]
  | .error _ => .blocked "unexpected throw"

theorem complete_eq (strict bare) : view (complete strict bare) (global "x") =
    FunctionResolution.Effects.complete strict bare := by
  rw [complete,after,invoke_eq (fall_eq strict bare),FunctionResolution.Effects.complete]
  dsimp only
  apply continue_eq; rintro ⟨r,t⟩
  cases r with
  | ok v => dsimp only; rw [peeking (read_eq ..)]; rfl
  | error => rfl

end JsProof.Test262.FunctionResolutionComposition

import FlowFunctionResolutionCase

/-!
A call on the right-hand side of a var initializer runs before assignment.
The initializer consumes only successful values. An exceptional completion
escapes with its actual store and cannot run the assignment or the tail.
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

def setX (strict : Bool) (v : V) : Statement := .read fun g =>
  if strict && (g.own (key "x")).isNone then .blocked "unresolved strict assignment"
  else (put (key "x") v).bind fun _ => .done (.normal (some v))

theorem setX_eq (strict v g) :
    effect (setX strict v) g = FunctionResolution.Effects.setX strict v g := by
  rw [setX,effect,FunctionResolution.Effects.setX]; split
  · rfl
  · rw [resume,put_eq];rfl

def localCall (strict : Bool) (x : V) : Statement :=
  let f := (enter strict [] []).assign "x" .undef
  let active := f.assign "x" x
  fetch (active.get "x") fun v => .done (.returned v)

theorem localCall_eq (strict v g) :
    effect (localCall strict v) g = FunctionResolution.Effects.localCall strict v g := rfl

def returnX : Statement :=
  (read (.name "x")).bind fun v => .done (.returned v)

theorem returnX_eq (g) : effect returnX g = FunctionResolution.Effects.returnX g := by
  rw [returnX,accessing (read_eq ..)];rfl

def abrupt (strict : Bool) (e : V) (tail : Statement) :=
  let f := (enter strict ["message"] [e]).assign "x" (num 1)
  follow (fetch (f.get "message") fun v => .done (.thrown v)) tail

theorem abrupt_eq (ok : ∀ g, effect tail g = a g) (strict v g) :
    effect (abrupt strict v tail) g = FunctionResolution.Effects.abrupt strict v a g := by
  apply follow_eq _ ok
  intro s; rfl

def initializeVar (name : String) (body : Statement) : Code Object (Except V V) :=
  (invoke .undef body).bind fun
  | .error e => .done (.error e)
  | .ok v => (put (key name) v).bind fun _ => .done (.ok v)

theorem initializeVar_eq (ok : ∀ g, effect body g = a g) (name g) :
    effect (initializeVar name body) g = FunctionResolution.Effects.initializer name a g := by
  rw [initializeVar,sequence,invoke_eq ok,FunctionResolution.Effects.initializer]
  apply continue_eq
  rintro ⟨r,t⟩
  cases r with
  | error _ => rfl
  | ok v => dsimp only; rw [resume,put_eq];rfl

theorem skipped (strict e tail g name) :
    Trace (initializeVar name (abrupt strict e tail)) g (.error e) g := by
  rw [Trace,trace_iff,initializeVar_eq (abrupt_eq (a := effect tail) (fun _ => rfl) strict e)]
  exact (FunctionResolution.Effects.throws strict e (effect tail) g name).2

def catchValue (strict : Bool) (e : V) : Code Object (List V) :=
  (initializeVar "x" (abrupt strict e (localCall strict (num 1)))).bind fun
  | .error v => (read (.name "x")).bind fun x => .done [v,x]
  | .ok _ => .blocked "the protected initializer should throw"

theorem catch_eq (strict v) :
    view (catchValue strict v) (global "x") = FunctionResolution.Effects.catchValue strict v := by
  rw [catchValue,after,trace_iff.mp (skipped ..),some_bind,FunctionResolution.Effects.caught]
  rfl

def nullResult (strict : Bool) : Code Object (List V) :=
  (initializeVar "x" (localCall strict (.primitive .null))).bind fun
  | .ok _ => (read (.name "x")).bind fun x => .done [x]
  | _ => .blocked "unexpected throw"

theorem null_eq (strict) :
    view (nullResult strict) (global "x") =
      (do pure [← FunctionResolution.Effects.nullResult strict]) := by
  rw [nullResult,after,initializeVar_eq (localCall_eq strict _),FunctionResolution.Effects.null_done]
  rfl

end JsProof.Test262.FunctionResolutionComposition

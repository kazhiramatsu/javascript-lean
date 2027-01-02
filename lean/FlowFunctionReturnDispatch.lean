import FlowFunctionReturnInstall
import FlowFunctionReturnEscape

/-!
Property lookup and binding resolution take different abrupt paths.
A missing member raises TypeError. A genuinely unresolvable name
allocates a ReferenceError instance. Both bypass the following write,
declaration or eval, while an unsupported invocation stays blocked.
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

open FunctionReturn.Factory (Route realm)

abbrev Reply := Objects.Completion V

def dispatch : Option V → Code World Reply
  | some (.object j) => (invoke j []).bind fun v => .done (.normal v)
  | some (.primitive .undef) => .done .typeError
  | none => .read fun h => insist (h.extra.globals.own (key "func")).isNone
      ((fresh {prototype := some 7}).bind fun j => .done (.throwValue (.object j)))
  | _ => .blocked "unsupported callable"

theorem dispatch_eq (v h) :
    effect (dispatch v) h = (match v with
      | some (.object j) => do pure (.normal (← FunctionReturn.invoke h j []),h)
      | some (.primitive .undef) => pure (.typeError,h)
      | none => do
          guard ((h.extra.globals.own (key "func")).isNone)
          let (e,t) := h.allocate {prototype := some 7}
          pure (.throwValue (.object e),t)
      | _ => none) := by
  cases v with
  | none =>
    rw [dispatch,effect,test]; rfl
  | some value =>
    cases value with
    | object j => rw [dispatch,access (invoke_eq ..)]; rfl
    | primitive d => cases d <;> rfl
    | _ => rfl

def resolve (r : Route) (i : ObjectId) (f : Frame) : Code World Reply :=
  if r.member then (read i "func").bind fun v => dispatch (some v)
  else dispatch (f.get "func")

theorem resolve_eq (r i f h) :
    effect (resolve r i f) h = FunctionReturn.Factory.resolve r i f h := by
  unfold resolve FunctionReturn.Factory.resolve
  dsimp only
  split
  · rw [access (read_eq ..)]
    apply continue_eq; intro v
    rw [return_eq]; exact dispatch_eq _ _
  · rw [return_eq]; exact dispatch_eq _ _

def continueCall (r : Route) (i : ObjectId) (f : Frame) (v : V) : Code World Reply :=
  (put i "id" v).bind fun _ =>
    (match r with
    | .absent _ => method i f r.answer
    | .beforeEval _ => evaluate f r.answer
    | _ => (.done f : Code World Frame)).bind fun _ => .done (.normal .undef)

theorem continueCall_eq (r i f v h) :
    effect (continueCall r i f v) h = FunctionReturn.Factory.after r i f v h := by
  unfold continueCall FunctionReturn.Factory.after
  rw [resume,put_eq]
  apply continue_eq; intro t
  cases r with
  | absent _ => rw [sequence,method_eq]; rfl
  | _ => rfl

def factory (strict : Bool) (r : Route) : Compiled State := fun i =>
  (preCall strict r i).bind fun f =>
    Flow.ObjectEffect.next (resolve r i f) (continueCall r i f)

theorem factory_eq (strict r) : Models (FunctionReturn.Factory.body strict r) (factory strict r) := by
  intro i h
  rw [factory,sequence,before_eq,FunctionReturn.Factory.body]
  apply continue_eq
  rintro ⟨f,t⟩
  dsimp only
  rw [Flow.ObjectEffect.next,sequence,resolve_eq]
  apply continue_eq
  rintro ⟨c,u⟩
  cases c with
  | normal v => exact continueCall_eq ..
  | _ => rfl

theorem abrupt {r f} {out : Reply} (stage : Trace (preCall strict r i) h f t)
    (err : out = .typeError ∨ ∃ v, out = .throwValue v)
    (raised : Trace (resolve r i f) t out u) :
    Trace (factory strict r i) h out u := by
  refine bind_iff.mpr ⟨_,_,stage,bind_iff.mpr ⟨_,_,raised,?_⟩⟩
  rcases err with rfl|⟨_,rfl⟩ <;> exact done_iff.mpr ⟨rfl,rfl⟩

end JsProof.Test262.FunctionReturnComposition

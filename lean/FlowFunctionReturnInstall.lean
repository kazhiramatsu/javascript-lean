import FlowFunctionReturnWorld

/-!
Direct eval and declaration timing. Strict eval contributes to the same
counter and heap, but its variable environment does not escape. Installing
a local declaration does not attach that declaration to this.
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

def install (f : Frame) (v : V) : Code World Frame :=
  (declare "func" ⟨.constant v,f.strict,f.localNames⟩).bind fun j =>
    .done (f.assign "func" (.object j))

theorem install_eq (f x h) :
    effect (install f x) h = some (FunctionReturn.Factory.install f h x) := rfl

def evaluate (f : Frame) (v : V) : Code World Frame :=
  .read fun h => .write {h with extra := {h.extra with evalCount := h.extra.evalCount + 1}}
    ((install f v).bind fun g => .done (if f.strict then f else g))

theorem evaluate_eq (f x h) :
    effect (evaluate f x) h = some (FunctionReturn.Factory.evaluate f h x) := rfl

theorem eval_scope {f g} (ok : Trace (evaluate f x) h g t) :
    t.extra.evalCount = h.extra.evalCount + 1 ∧
    (f.strict = true → g = f) ∧
    (f.strict = false → ∃ i, g.get "func" = some (.object i) ∧ Trace (invoke i []) t x t) := by
  have eq := Option.some.inj ((evaluate_eq f x h).symm.trans (trace_iff.mp ok))
  refine ⟨?_,?_,?_⟩
  · exact (congrArg (fun r => r.2.extra.evalCount) eq).symm
  · intro sf
    exact (congrArg Prod.fst eq).symm.trans (FunctionReturn.Factory.isolated f h x sf)
  · intro sf
    have e := FunctionReturn.Factory.injected f h x sf
    rw [eq] at e
    obtain ⟨⟨i,name,ran⟩,_⟩ := e
    refine ⟨i,name,?_⟩
    rw [Trace,trace_iff,invoke_eq,ran]; rfl

def method (i : ObjectId) (f : Frame) (x : V) : Code World Frame :=
  (declare "" ⟨.constant x,f.strict,f.localNames⟩).bind fun j =>
    (put i "func" (.object j)).bind fun _ => .done f

theorem method_eq (i f x h) :
    effect (method i f x) h = FunctionReturn.Factory.assignMethod i f h x := by
  rw [method,sequence,declare_eq,FunctionReturn.Factory.assignMethod]
  rw [show ∀ {A B : Type} (v : A) (k : A → Option B), (some v >>= k) = k v from
    fun _ _ => rfl]
  rw [resume,put_eq]; rfl

def hoist (strict : Bool) (r : Route) : Code World Frame :=
  let f := enter strict [] []
  match r with
  | .localCall _ | .hidden _ => install f r.answer
  | _ => .done f

def preCall (strict : Bool) (r : Route) (i : ObjectId) : Code World Frame :=
  (hoist strict r).bind fun f =>
    (put i "id" (num 0)).bind fun _ =>
      match r with
      | .assigned _ => method i f r.answer
      | .direct _ => evaluate f r.answer
      | _ => .done f

theorem before_eq (strict r i h) :
    effect (preCall strict r i) h = FunctionReturn.Factory.prepare strict r i h := by
  rw [preCall,sequence]
  unfold FunctionReturn.Factory.prepare
  cases r <;> dsimp only [hoist,install_eq,effect] <;>
    rw [show ∀ {A B : Type} (v : A) (k : A → Option B), (some v >>= k) = k v from
      fun _ _ => rfl] <;> rw [resume,put_eq] <;>
    apply continue_eq <;> intro t <;> first | rfl | exact method_eq ..

end JsProof.Test262.FunctionReturnComposition

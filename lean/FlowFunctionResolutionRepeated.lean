import FlowFunctionResolutionLast

/-!
Invoking a repeated declaration before and after its textual occurrences.
Neither the repeated declarations nor the two calls allocate another
function during evaluation. A separate comparison preserves the result
test for arbitrary values rather than folding it to a constant.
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

open FunctionReturnComposition (declare declare_eq invoke invoke_eq)
open FunctionResolution.Last (select NoName)
open EvalObject (put put_eq)

def repeated (strict : Bool) (x y : V) : Code World (List V) :=
  (create strict "__func" [("__func",x),("__func",y)] []).bind fun _ =>
    (resolve "__func").bind fun saved =>
      (call "__func").bind fun a =>
        (call "__func").bind fun b =>
          (resolve "__func").bind fun i => .done [flag (saved == i),a,b]

theorem repeated_eq (strict x y) :
    view (repeated strict x y) (base {}) = FunctionResolution.Repeated.run strict x y := by
  rw [repeated,next,create_eq,FunctionResolution.Repeated.run]
  apply continue_eq; intro h
  rw [peeking (resolve_eq ..)]; apply continue_eq; intro saved
  rw [peeking (call_eq ..)]; apply continue_eq; intro a
  rw [peeking (call_eq ..)]; apply continue_eq; intro b
  rw [peeking (resolve_eq ..)]; rfl

def compare (strict : Bool) (x y : V) : Code World (List V) :=
  (repeated strict x y).bind fun
  | [same,a,b] => .done [same,flag (decide (a = b))]
  | _ => .blocked "missing observations"

theorem mapped {s : S} (x : Code S A) (k : A → Code S B)
    (f : A → Option B) (ok : ∀ a t, view (k a) t = f a) :
    view (x.bind k) s = (view x s >>= f) := by
  rw [after,view]
  rcases effect x s with _|⟨a,t⟩
  · rfl
  · exact ok a t

theorem compare_eq (strict x y) :
    view (compare strict x y) (base {}) = (do
      let [same,a,b] ← FunctionResolution.Repeated.run strict x y | none
      pure [same,flag (decide (a = b))]) := by
  rw [compare,← repeated_eq]
  apply mapped
  intro xs t
  match xs with
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_ => rfl

def old (strict : Bool) (ds : List (String × V)) : Code World (List V) :=
  (create strict "__func" ds []).bind fun _ => (call "__func").bind fun v => .done [v]

theorem old_eq (strict ds) :
    view (old strict ds) (base {}) = (do pure [← FunctionResolution.Repeated.oldCall strict ds]) := by
  rw [old,next,create_eq,FunctionResolution.Repeated.oldCall]
  cases FunctionResolution.Last.create strict "__func" ds [] with
  | none => rfl
  | some t => rw [some_bind,peeking (call_eq ..)];rfl

def both (strict : Bool) (x y : V) : Code World (List V) :=
  (create strict "__func" [("__func",x),("__func",y)] []).bind fun _ =>
    (call "__func").bind fun a => (call "__func").bind fun b => .done [a,b]

theorem both_eq (strict x y) :
    view (both strict x y) (base {}) = FunctionResolution.Repeated.twoCalls strict x y := by
  rw [both,next,create_eq,FunctionResolution.Repeated.twoCalls]
  apply continue_eq; intro h
  rw [peeking (call_eq ..)]; apply continue_eq; intro _
  rw [peeking (call_eq ..)]; rfl

theorem both_result (strict x y) :
    ∃ h : World, h.nodes.length = 6 ∧ Trace (both strict x y) (base {}) [y,y] h ∧ Trace (call "__func") h y h := by
  obtain ⟨h,alloc,len,_,_,hit⟩ := survives
    (FunctionResolution.Last.last "__func" y [("__func",x)]) strict []
  exact ⟨h,len,then_iff.mpr ⟨_,alloc,bind_iff.mpr ⟨_,_,hit,bind_iff.mpr
    ⟨_,_,hit,done_iff.mpr ⟨rfl,rfl⟩⟩⟩⟩,hit⟩

end JsProof.Test262.FunctionResolutionComposition

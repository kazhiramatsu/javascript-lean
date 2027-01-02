import FlowFunctionReturnRun
import Test262FunctionAlias

/-!
Nested immediately invoked functions. Each closure has a distinct
prototype and function object. Unwinding consumes its local completion,
returning undefined and retaining every allocation in the caller's heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionAliasComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Object ObjectId Heap Calls Key)
open Values (Text)
open GeneratorMeta (V num key str flag)
open FunctionReturn (World State Frame Env enter setup readAt putAt)
open FunctionNew (Form base)
open FunctionAlias (Mode)
open FunctionAlias.Copy (text)
open FunctionNewComposition (ordinary ordinary_eq)
open FunctionReturnComposition (declare declare_eq read read_eq put put_eq result result_eq
  inspect inspect_eq create create_eq lift lift_bind start answer answer_iff after peeking seeing)
open EvalBaseComposition (fresh fresh_eq Compiled Models)
variable {A B S : Type} {h t : World} {i j : ObjectId} {x y : V}
  {strict : Bool} {p : FunctionAlias.Program}

open FunctionAlias.Nest (allocate)

def nested : Nat → Code (Heap S) (TryFlow.Result V)
  | 0 => .done (.normal none)
  | n + 1 => (ordinary "" 0).bind fun _ =>
    (ReturnFlowComposition.invoke .undef (nested n)).bind fun
    | .ok v => .done (.normal (some v))
    | .error _ => .blocked "an empty closure cannot throw"

theorem nested_eq (n) (h : Heap S) :
    effect (nested n) h = FunctionAlias.Nest.code n h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    rw [nested,sequence,ordinary_eq,FunctionAlias.Nest.code]
    rw [show ∀ {A B : Type} (v : A) (k : A → Option B), (some v >>= k) = k v from
      fun _ _ => rfl]
    rw [sequence,ReturnFlowComposition.invoke_eq ih]
    apply continue_eq
    rintro ⟨r,t⟩
    cases r <;> rfl

def chain (n : Nat) : Code (Heap S) (List V) :=
  (nested (n+1)).bind fun
  | .normal (some v) => .done [v]
  | _ => .blocked "missing ordinary return"

theorem nesting (n) (h : Heap S) :
    Trace (chain n) h [.undef] (allocate (n+1) h) := by
  rw [Trace,trace_iff,chain,sequence,nested_eq,FunctionAlias.Nest.complete]; rfl

theorem fresh_pairs {n} {h t : Heap S} {vs} (ok : Trace (chain n) h vs t) :
    vs = [.undef] ∧ t.nodes.length = h.nodes.length + (n+1)*2 ∧ t.extra = h.extra ∧
    ∀ i o, h.node i = some o → t.node i = some o := by
  obtain ⟨rfl,rfl⟩ := unique (nesting ..) ok
  exact ⟨rfl,FunctionAlias.Nest.growth ..⟩

theorem chain_eq (n) :
    answer (chain n) (base {}) = FunctionAlias.nest n := by
  rw [answer,trace_iff.mp (nesting ..),FunctionAlias.nest,FunctionAlias.Nest.complete];rfl

def typeOf (n : Nat) (strict : Bool) : Code World V :=
  (declare "f1" ⟨.constant (num n),strict,[]⟩).bind fun i => .read fun h =>
    fetch (FunctionReturn.bodyAt i h.extra.functions) fun _ => .done (str "function")

theorem type_eq (n strict) :
    answer (typeOf n strict) (base {}) = FunctionAlias.functionType n strict := by
  rw [typeOf,after,declare_eq,FunctionAlias.functionType];rfl

end JsProof.Test262.FunctionAliasComposition

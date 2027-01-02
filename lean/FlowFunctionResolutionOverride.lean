import FlowFunctionResolutionLast

/-!
A function declaration and a var initializer share their target cell.
The local case does not materialize a global binding. In the method case
the data property is initialized with the function identity and the call
resolves that same identity through the ordinary property access plan.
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
open EvalBaseComposition (fresh fresh_eq)

def globalRun (strict : Bool) (x : V) : Code World (List V) :=
  (create strict "__decl" [("__decl",num 1)] [key "__decl"]).bind fun _ =>
  (defined "__decl").bind fun tag =>
  (assign "__decl" x).bind fun _ => .read fun t =>
    fetch (value t.extra.globals (.name "__decl")) fun v => .done [tag,v]

theorem globalRun_eq (strict x) :
    view (globalRun strict x) (base {}) = FunctionResolution.Override.globalRun strict x := by
  rw [globalRun,next,create_eq,FunctionResolution.Override.globalRun]
  apply continue_eq; intro h
  rw [peeking (defined_eq ..)]
  apply continue_eq; intro tag
  rw [next,assign_eq]
  apply continue_eq; intro t
  rw [view,effect,← view,fetching]; rfl

def localRun (strict : Bool) (x : V) : Code World (List V) :=
  (pick "__decl" [("__decl",num 1)]).bind fun selected =>
  fetch selected fun v =>
  (declare "__decl" ⟨.constant v,strict,[]⟩).bind fun i => .read fun h =>
    let f := (enter strict [] []).assign "__decl" (.object i)
    fetch (f.get "__decl") fun
    | .object j => fetch (bodyAt j h.extra.functions) fun _ =>
      let g := f.assign "__decl" x
      insist (h.extra.globals.own (key "__decl")).isNone
        (fetch (g.get "__decl") fun v => .done [str "function",v])
    | _ => .blocked "missing declared function"

theorem localRun_eq (strict x) :
    view (localRun strict x) (base {}) = FunctionResolution.Override.localRun strict x := by
  rw [localRun,after,pick_eq,some_bind,fetching,FunctionResolution.Override.localRun]
  apply continue_eq; intro v
  rw [after,declare_eq,some_bind];rfl

def methodStore (strict : Bool) (x : V) : Code World Unit :=
  (declare "__ziggy__func" ⟨.constant x,strict,[]⟩).bind fun fnId =>
  (declareVars "__ziggy__func" fnId []).bind fun _ =>
  (fresh {prototype := some 0}).bind fun i => .read fun t =>
    fetch (value t.extra.globals (.name "__ziggy__func")) (FunctionReturnComposition.put i "ziggy")

theorem methodStore_eq (strict x) :
    store (methodStore strict x) (base {}) = FunctionResolution.Method.stored strict x := by
  rw [methodStore,store_bind,declare_eq,some_bind,store_then,declareVars_eq,some_bind,
    store_bind,fresh_eq,some_bind,store_read,store_fetch,FunctionResolution.Method.stored]
  apply continue_eq; intro fn
  exact FunctionReturnComposition.put_eq ..

def method (strict : Bool) (x : V) : Code World (List V) :=
  (methodStore strict x).bind fun _ => (FunctionReturnComposition.read 6 "ziggy").bind fun
  | .object i => .read fun t => fetch (bodyAt i t.extra.functions) fun _ =>
    (invoke i []).bind fun v => .done [str "function",v]
  | _ => .blocked "expected function on receiver"

theorem method_eq (strict x) :
    view (method strict x) (base {}) = FunctionResolution.Method.run strict x := by
  rw [method,next,methodStore_eq,FunctionResolution.Method.run]
  apply continue_eq; intro h
  rw [peeking (FunctionReturnComposition.read_eq ..)]
  apply continue_eq; intro v
  cases v with
  | object i =>
    dsimp only
    rw [view,effect,← view,fetching]
    apply continue_eq; intro _
    rw [peeking (invoke_eq ..)]; rfl
  | _ => rfl

end JsProof.Test262.FunctionResolutionComposition

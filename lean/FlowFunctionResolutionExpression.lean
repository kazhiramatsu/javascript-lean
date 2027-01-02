import FlowFunctionResolutionLast

/-!
Function expression evaluation reads the pre-existing variable before
installation, then installs two different function identities. Named
expressions capture a private self-reference. That name is not global.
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
open FunctionResolution.Expression (initial)

def attempt : Code World (Objects.Completion V) := .read fun h =>
  fetch (value h.extra.globals (.name "__func")) fun
  | .primitive .undef => .done .typeError
  | .object i => (invoke i []).bind fun x => .done (.normal x)
  | _ => .blocked "unmodeled call target"

theorem attempt_eq (h) : effect attempt h =
    (FunctionResolution.Expression.attempt h).map (fun a => (a,h)) := by
  rw [attempt,effect,FunctionResolution.Expression.attempt]
  cases value h.extra.globals (.name "__func") with
  | none => rfl
  | some v =>
    cases v with
    | primitive d => cases d <;> rfl
    | object i =>
      rw [some_bind]
      dsimp only [fetch]
      rw [accessing (invoke_eq ..)]
      cases FunctionReturn.invoke h i [] <;> rfl
    | _ => rfl

def install (strict named : Bool) (x : V) : Code World Unit := .read fun h =>
  let env := if named then [("__func",Objects.Value.object (h.nodes.length+1))] else []
  (declare "__func" ⟨.constant x,strict,env⟩).bind fun i => assign "__func" (.object i)

theorem install_eq (strict named x h) :
    store (install strict named x) h = FunctionResolution.Expression.install strict named x h := by
  rw [install,store_read,FunctionResolution.Expression.install]
  dsimp only
  rw [store_bind,declare_eq,some_bind,assign_eq]

def expressions (strict named : Bool) (x y : V) : Code World (List V) :=
  attempt.bind fun
  | .typeError => (install strict named x).bind fun _ => attempt.bind fun
    | .normal a => (install strict named y).bind fun _ => attempt.bind fun
      | .normal b => .done [flag true,a,b]
      | _ => .blocked "second call failed"
    | _ => .blocked "first call failed"
  | _ => .blocked "expected TypeError before initialization"

theorem expressions_eq (strict named x y) :
    view (expressions strict named x y) initial = FunctionResolution.Expression.run strict named x y := by
  rw [expressions,peeking (attempt_eq ..),FunctionResolution.Expression.run]
  apply continue_eq; intro r
  cases r with
  | typeError =>
    dsimp only
    rw [next,install_eq]
    apply continue_eq; intro h
    rw [peeking (attempt_eq ..)]
    apply continue_eq; intro first
    cases first with
    | normal a =>
      dsimp only
      rw [next,install_eq]
      apply continue_eq; intro t
      rw [peeking (attempt_eq ..)]
      apply continue_eq; intro second
      cases second <;> rfl
    | _ => rfl
  | _ => rfl

theorem changed (strict named x y) :
    ∃ h u, Trace (install strict named x) initial () h ∧ Trace (install strict named y) h () u ∧
      Trace (resolve "__func") h 5 h ∧ Trace (resolve "__func") u 7 u ∧
      Trace (invoke 5 []) u x u ∧ Trace (invoke 7 []) u y u := by
  obtain ⟨h,u,hx,hy,old,recent,a,b⟩ := (FunctionResolution.Expression.changes strict named x y).2.1
  refine ⟨h,u,store_trace.mpr ((install_eq ..).trans hx),store_trace.mpr ((install_eq ..).trans hy),
    ?_,?_,?_,?_⟩
  · rw [Trace,trace_iff,resolve_eq,old];rfl
  · rw [Trace,trace_iff,resolve_eq,recent];rfl
  · rw [Trace,trace_iff,invoke_eq,a];rfl
  · rw [Trace,trace_iff,invoke_eq,b];rfl

def named (strict : Bool) (n : Nat) : Code World Unit :=
  (declare "__exp__func" ⟨.constant (num n),strict,[("__exp__func",.object 5)]⟩).bind fun i =>
    assign "__func" (.object i)

theorem named_eq (strict n) : store (named strict n) initial =
    FunctionResolution.Expression.named strict n := by
  rw [named,store_bind,declare_eq,some_bind,assign_eq];rfl

def privateResult (strict : Bool) (n : Nat) : Code World (List V) :=
  (named strict n).bind fun _ => .read fun h =>
    insist (h.extra.globals.own (key "__exp__func")).isNone
      ((defined "__func").bind fun v => .done [v,str "undefined"])

theorem private_eq (strict n) : view (privateResult strict n) initial =
    FunctionResolution.Expression.privateResult strict n := by
  rw [privateResult,next,named_eq,FunctionResolution.Expression.privateResult]
  apply continue_eq; intro h
  rw [view,effect,test]
  cases (h.extra.globals.own (key "__exp__func")).isNone with
  | false => rfl
  | true =>
    change view _ h = _
    rw [peeking (defined_eq ..)];rfl

end JsProof.Test262.FunctionResolutionComposition

import FlowCallWithExit
import FlowCallWithObserve

/-!
The global and the holder both expose getRight. Each call reads the
current function identity and enters its registered constant body.
The typo resukt is part of the admitted script.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.CallWithComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Object ObjectId Heap)
open Objects.Compound
open Values (Text)
open GeneratorMeta (V key num flag str)
open FunctionResolution (string)
open WithCapture (Memory Store State Chain Record Action ctx data variableSlot)
open WithCaptureComposition (Block Right Models saved inStore inStore_eq load load_eq normal
  normal_eq write write_eq constant constant_eq under under_eq close close_eq capture capture_eq
  call call_eq raise raise_eq with_step with_store with_project returned returned_eq)
open ReturnFlowComposition (follow follow_eq)
open FunctionResolutionComposition (CasePlan view view_iff after next peeking fetching seeing some_bind)
open WithEval (globalScope environment)
variable {A B : Type} {s t u : State} {h g : Store} {v : V} {op : Action}

def world (h : Store) (old outer : V) : FunctionReturn.World :=
  let make := fun v => FunctionReturn.Closure.mk (.constant v) false []
  ⟨h.nodes,{functions := [(2,make old),(3,make outer),(4,make (flag false))]}⟩

def member (h : Store) (obj : ObjectId) (old outer : V) : Code State V :=
  (read h obj "getRight").bind fun
  | .object i => fetch (h.node i) fun _ =>
      (isolate (world h old outer) (FunctionReturnComposition.invoke i [])).bind fun r => .done r.1
  | _ => .blocked "expected method"

theorem member_eq (h obj old outer s) :
    view (member h obj old outer) s = CallWith.Exit.callable h obj old outer := by
  rw [member,peeking (read_eq ..),CallWith.Exit.callable]
  apply continue_eq; intro v
  cases v with
  | object i =>
    dsimp only
    rw [fetching]
    apply continue_eq;intro _
    rw [view,sequence,isolate_eq,FunctionReturnComposition.invoke_eq]
    change _ = FunctionReturn.invoke (world h old outer) i []
    cases FunctionReturn.invoke (world h old outer) i [] <;> rfl
  | _ => rfl

def inspect (old outer : V) : Code State (List V) := .read fun s =>
  (read s.heap 0 "p1").bind fun a =>
  (peek (member s.heap 0 old outer)).bind fun b =>
  (read s.heap 1 "p1").bind fun c =>
  (peek (member s.heap 1 old outer)).bind fun d =>
  (read s.heap 0 "resukt").bind fun e => .done [a,b,c,d,e]

def exitRun (retn : Bool) (old outer next : V) :=
  (normal (exit retn next)).bind fun _ => inspect old outer

theorem exitRun_eq (retn x n old outer next) :
    view (exitRun retn old outer next) (CallWith.Exit.initial retn x n) =
      CallWith.Exit.run retn x n old outer next := by
  rw [exitRun,FunctionResolutionComposition.next,normal_eq (exit_eq _ _),CallWith.Exit.run]
  apply continue_eq;intro s
  rw [inspect,observing,peeking (read_eq ..)];apply continue_eq;intro a
  rw [peeking (peek_eq ..),member_eq];apply continue_eq;intro b
  rw [peeking (read_eq ..)];apply continue_eq;intro c
  rw [peeking (peek_eq ..),member_eq];apply continue_eq;intro d
  rw [peeking (read_eq ..)];rfl

end JsProof.Test262.CallWithComposition

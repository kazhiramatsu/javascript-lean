import FlowCallWithEffects

/-!
A closure made in the environment can retain the original object
despite a later replacement of its global binding. A failed deletion
is an observed Boolean result, separate from an abrupt completion.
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

open CallWith.Captured (small fresh)
open WithCaptureComposition (receive receive_eq)
open Objects (Descriptor)

def failedDelete : Code State Unit := .read fun s =>
  (isolate s.heap (WithEvalComposition.claim (ctx "__obj") s.chain globalScope)).bind fun r =>
    (isolate r.2 (Flow.OrdinaryAccess.remove 0 (key "__obj"))).bind fun out =>
      match out.1 with
      | .normal false => .write ⟨s.chain,out.2⟩ (.done ())
      | _ => .blocked "expected a non-configurable property"

theorem failed_eq (s) : store failedDelete s = CallWith.failedDelete s := by
  rw [failedDelete,store_read,store_bind,isolate_eq,store_effect,WithEvalComposition.claim_eq,
    CallWith.failedDelete]
  cases WithEval.claim (ctx "__obj") s.chain globalScope s.heap with
  | none => rfl
  | some t =>
    dsimp only [Bind.bind,Option.bind,Option.map]
    have same :
        effect (Flow.OrdinaryAccess.remove 0 (key "__obj")) t =
        Objects.Deletion.remove t 0 (key "__obj") := by
      rw [implementation_eq (Flow.OrdinaryAccess.remove_iff ..),Properties.delete,
        Objects.Deletion.remove];cases t.node 0 <;> rfl
    rw [store_bind,isolate_eq,same]
    cases Objects.Deletion.remove t 0 (key "__obj") with
    | none => rfl
    | some z => rcases z with ⟨(_|_)|_|_,u⟩ <;> rfl

def literal (props : List (Objects.Key × Descriptor)) : Right := fun _ =>
  (Flow.OrdinaryAccess.fresh {properties := props}).bind fun i => .done (.object i)

def replaceObject (props : List (Objects.Key × Descriptor)) :=
  normal (write "__obj" globalScope (literal props) true)

theorem replace_eq (props s) : store (replaceObject props) s = CallWith.replaceObject props s :=
  normal_eq (write_eq (f := literal props) (rhs := fun _ h =>
    let (i,t) := h.allocate {properties := props}
    some (.object i,t)) (fun _ _ => rfl) "__obj" globalScope true) s

def localCall : Code State V :=
  inStore fun rs => (capture "" "a" environment rs).bind receive

theorem local_eq : Models localCall CallWith.localCall := by
  intro s
  rw [localCall,inStore_eq,sequence,capture_eq _ _ _ _ _,CallWith.localCall]
  apply congrArg
  apply continue_eq;rintro ⟨x,t⟩
  cases x with
  | object i => exact receive_eq ..
  | _ => rfl

def captureA := close "__func" "a" environment

theorem captureA_eq (s) : effect captureA s = CallWith.Captured.captureA s :=
  close_eq "__func" "a" environment s

def destination := save (call "__func")

theorem destination_eq (s) : effect destination s = CallWith.Captured.destination s :=
  save_eq (call_eq "__func") s

def place (inside : Bool) : Code State V :=
  if inside then
    (normal (withName globalScope (save localCall))).bind fun _ => result
  else
    (normal (close "__func" "a" globalScope)).bind fun _ =>
    (normal (withName globalScope destination)).bind fun _ => result

theorem place_eq (inside x y) :
    view (place inside) (if inside then small x y else fresh x y) =
      CallWith.Captured.first x y inside := by
  rw [place,CallWith.Captured.first]
  cases inside with
  | true =>
    rw [ite_eq_left rfl,ite_eq_left rfl,ite_eq_left rfl,next,
      normal_eq (withName_eq (save_eq local_eq) _)]
    exact continue_eq result_eq
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte]
    rw [next,normal_eq (close_eq _ _ _)]
    apply continue_eq; intro s
    rw [next,normal_eq (withName_eq destination_eq _)]
    exact continue_eq result_eq

end JsProof.Test262.CallWithComposition

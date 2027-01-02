import FlowCallWithCallee

/-!
A return delivers the local value to the caller's assignment. A
throw reaches its catch after restoration, so the handler reads the
outer value instead. Both routes preserve the writes to the with object.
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

open CallWith.Exit (activation restore)
open WithCaptureComposition (simple simple_eq writeUsing)
open GeneratorMeta (fn)

def context := {ctx "getRight" with load := fun h id =>
  if id = 0 then h.extra.inner else none}

def replace (retn : Bool) :=
  writeUsing context environment (fun _ =>
    (Flow.OrdinaryAccess.fresh (fn 0 "getRight" 0)).bind fun i => .done (.object i)) retn

theorem replaceBody_eq (retn s) : effect (replace retn) s = CallWith.Exit.replace retn s :=
  writeUsing_eq (f := fun _ =>
    (Flow.OrdinaryAccess.fresh (fn 0 "getRight" 0)).bind fun i => .done (.object i))
    (rhs := fun _ h =>
      let (i,u) := h.allocate (fn 0 "getRight" 0)
      some (.object i,u)) (fun _ _ => rfl) context environment retn s

def leave (retn : Bool) : Block :=
  (load "p1" environment).bind fun v => .done (if retn then .returned v else .thrown v)

theorem leave_eq (retn s) : effect (leave retn) s = CallWith.Exit.leave retn s := by
  rw [leave,with_step (load_eq _ _),CallWith.Exit.leave];rfl

def transfer (retn : Bool) (next : V) :=
  withName globalScope (follow (simple "p1" environment next)
    (follow (replace retn) (leave retn)))

theorem transfer_eq (retn next s) :
    effect (transfer retn next) s = CallWith.Exit.body retn next s :=
  withName_eq (follow_eq (simple_eq "p1" environment next false)
    (follow_eq (replaceBody_eq retn) (leave_eq retn))) globalScope s

def dispatch (retn : Bool) (next : V) := ReturnFlowComposition.invoke .undef (transfer retn next)

theorem dispatch_eq (retn next h) :
    effect (dispatch retn next) (activation retn h) = CallWith.Exit.invoke retn next h :=
  ReturnFlowComposition.invoke_eq (transfer_eq retn next) .undef _

theorem location (retn : Bool) (x n y : V) :
    ∃ t, Trace (dispatch retn y) (activation retn (CallWith.Exit.initial retn x n).heap)
        (if retn then .ok y else .error y) t ∧
      t.chain = [.frame 0,globalScope] ∧
      t.heap.extra.inner = (if retn then some .undef else none) ∧
      CallWith.read t.heap 0 "p1" = some x ∧ CallWith.read t.heap 1 "p1" = some y ∧
      CallWith.read t.heap 0 "getRight" = some (.object 3) ∧
      CallWith.read t.heap 1 "getRight" = some (.object 4) := by
  obtain ⟨t,ran,rest⟩ := CallWith.Exit.location retn x n y
  exact ⟨t,trace_iff.mpr ((dispatch_eq ..).trans ran),rest⟩

def fromCall (next : V) : Code Store V := .read fun h =>
  (isolate (activation true h) (dispatch true next)).bind fun
  | (.ok v,t) => .write (restore t.heap) (.done v)
  | _ => .blocked "expected return"

theorem fromCall_eq (next h) : effect (fromCall next) h = CallWith.Exit.fromCall next h := by
  rw [fromCall,effect,sequence,isolate_eq,dispatch_eq,CallWith.Exit.fromCall]
  cases CallWith.Exit.invoke true next h with
  | none => rfl
  | some z => obtain ⟨out,u⟩ := z;cases out <;> rfl

def raised (next : V) : Block := .read fun s =>
  (isolate (activation false s.heap) (dispatch false next)).bind fun
  | (.error v,t) => .write ⟨s.chain,restore t.heap⟩ (.done (.thrown v))
  | _ => .blocked "expected throw"

theorem raised_eq (next s) : effect (raised next) s = CallWith.Exit.raised next s := by
  rw [raised,effect,sequence,isolate_eq,dispatch_eq,CallWith.Exit.raised]
  cases CallWith.Exit.invoke false next s.heap with
  | none => rfl
  | some z => obtain ⟨out,u⟩ := z;cases out <;> rfl

def recover (_ : V) :=
  write "resukt" globalScope (fun rs => WithEvalComposition.load (ctx "p1") rs globalScope)

theorem recover_eq (v s) : effect (recover v) s = CallWith.Exit.caught v s :=
  write_eq (f := fun rs => WithEvalComposition.load (ctx "p1") rs globalScope)
    (rhs := fun rs h => WithCapture.load "p1" globalScope ⟨rs,h⟩)
    (fun rs h => WithEvalComposition.load_eq (ctx "p1") rs globalScope h) "resukt" globalScope false s

def exit (retn : Bool) (next : V) :=
  if retn then write "resukt" globalScope (fun _ => fromCall next)
  else TryFlowComposition.protect .undef (raised next) (some recover) none

theorem exit_eq (retn next s) : effect (exit retn next) s = CallWith.Exit.exit retn next s := by
  cases retn with
  | true =>
    exact write_eq (f := fun _ => fromCall next) (rhs := fun _ => CallWith.Exit.fromCall next)
      (fun _ => fromCall_eq next) "resukt" globalScope false s
  | false =>
    simp only [exit,CallWith.Exit.exit,Bool.false_eq_true,↓reduceIte]
    apply TryFlowComposition.protect_eq (raised_eq next)
    · exact recover_eq
    · trivial

end JsProof.Test262.CallWithComposition

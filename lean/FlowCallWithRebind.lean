import FlowCallWithPlacement

/-!
The do loop consumes an empty normal completion. The while loop
must instead consume an untargeted empty break. Replacing the global
holder changes the chain for future entries, leaving existing closures
bound to their original receiver.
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

open CallWith.Captured (fresh prior)

def once (body : Block) : Block :=
  body.bind fun
  | .normal none => .done (.normal (some .undef))
  | _ => .blocked "expected empty initializer"

theorem once_eq {body : Block} (law : ∀ s, effect body s = op s) (s) :
    effect (once body) s = CallWith.Captured.doOnce op s := by
  rw [once,sequence,law,CallWith.Captured.doOnce]
  apply continue_eq;rintro ⟨out,t⟩
  cases out with
  | normal v => cases v <;> rfl
  | _ => rfl

def stop (body : Block) : Block :=
  (follow body (.done (.stop none none))).bind fun
  | .stop none none => .done (.normal (some .undef))
  | _ => .blocked "expected an untargeted empty break"

theorem stop_eq {body : Block} (law : ∀ s, effect body s = op s) (s) :
    effect (stop body) s = CallWith.Captured.whileBreak op s := by
  rw [stop,sequence,follow_eq law (b := CallWith.Captured.breakNow) (fun _ => rfl),
    CallWith.Captured.whileBreak]
  apply continue_eq;rintro ⟨out,t⟩
  cases out with
  | stop label value => cases label <;> cases value <;> rfl
  | _ => rfl

def change (z : V) :=
  (normal (withName globalScope (once captureA))).bind fun _ =>
  failedDelete.bind fun _ =>
  (replaceObject [data "a" z]).bind fun _ =>
  normal (withName globalScope destination)

theorem change_eq (x y z) : store (change z) (fresh x y) = CallWith.Captured.changed x y z := by
  rw [change,store_then,normal_eq (withName_eq (once_eq captureA_eq) _),CallWith.Captured.changed]
  apply continue_eq;intro s
  rw [store_then,failed_eq]
  apply continue_eq;intro t
  rw [store_then,replace_eq]
  exact continue_eq (normal_eq (withName_eq destination_eq _))

theorem replacement_eq (x y z) :
    view ((change z).bind fun _ => result) (fresh x y) = CallWith.Captured.replace x y z := by
  rw [next,change_eq,CallWith.Captured.replace]
  exact continue_eq result_eq

def firstVersion : Code State Unit :=
  (load "__func" globalScope).bind fun
  | .primitive .undef =>
    (normal (withName globalScope (stop captureA))).bind fun _ => failedDelete
  | _ => .blocked "binding already initialized"

theorem first_eq (x b y) :
    store firstVersion (prior x b y) = CallWith.Captured.firstVersion x b y := by
  rw [firstVersion,with_store (load_eq _ _),CallWith.Captured.firstVersion]
  apply continue_eq;rintro ⟨obj,h⟩
  cases obj with
  | primitive d =>
    cases d with
    | undef =>
      dsimp only
      rw [store_then,normal_eq (withName_eq (stop_eq captureA_eq) _)]
      exact continue_eq failed_eq
    | _ => rfl
  | _ => rfl

def secondVersion (z w : V) :=
  (replaceObject [data "a" z,data "b" w]).bind fun _ =>
  (normal (withName globalScope (close "__func" "b" (.object 3 true)))).bind fun _ => failedDelete

theorem second_eq (z w s) : store (secondVersion z w) s = CallWith.Captured.secondVersion s z w := by
  rw [secondVersion,store_then,replace_eq,CallWith.Captured.secondVersion]
  apply continue_eq;intro t
  rw [store_then,normal_eq (withName_eq (close_eq _ _ _) _)]
  exact continue_eq failed_eq

theorem fresh_binding (x b y z w) :
    ∃ s t, Trace firstVersion (prior x b y) () s ∧ Trace (secondVersion z w) s () t ∧
      CallWith.Captured.code s = some ([environment,globalScope],y) ∧
      CallWith.Captured.code t = some ([.object 3 true,globalScope],w) ∧
      CallWith.read s.heap 0 "__func" = some (.object 2) ∧
      CallWith.read t.heap 0 "__func" = some (.object 4) ∧
      (WithCapture.Closure.mk "a" [environment,globalScope] environment).run t.heap =
        some (y,t.heap) := by
  obtain ⟨s,t,a,c,post⟩ := CallWith.Captured.fresh_bindings x b y z w
  exact ⟨s,t,store_trace.mpr ((first_eq ..).trans a),
    store_trace.mpr ((second_eq ..).trans c),post⟩

end JsProof.Test262.CallWithComposition

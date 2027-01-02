import FlowCallWithPlacement

/-!
Catching within a with block and catching after it has unwound
produce the same saved binding. Nested records are retained in
innermost-first order by the captured closure.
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

open CallWith.Captured (fresh nested)

def caught (body : Block) :=
  TryFlowComposition.protect .undef body (some fun _ => .done (.normal none)) none

theorem caught_eq {body : Block} (law : ∀ s, effect body s = op s) (s) :
    effect (caught body) s = CallWith.Captured.caught op s := by
  rw [caught,CallWith.Captured.caught];apply TryFlowComposition.protect_eq law
  · exact fun _ _ => rfl
  · trivial

def abrupt (payload : V) := follow captureA (raise payload)

theorem abrupt_eq (payload s) : effect (abrupt payload) s = CallWith.Captured.abrupt payload s :=
  follow_eq captureA_eq (raise_eq payload) s

def nestedAbrupt (payload : V) := withName globalScope (withName environment
  (follow (close "__func" "a" (.object 2 true)) (raise payload)))

theorem nested_eq (payload s) :
    effect (nestedAbrupt payload) s = CallWith.Captured.nestedAbrupt payload s :=
  withName_eq (withName_eq (follow_eq (close_eq "__func" "a" (.object 2 true))
    (raise_eq payload)) environment) globalScope s

theorem retained (x y z tag) :
    ∃ s, Trace (nestedAbrupt tag) (nested x y z) (.thrown tag) s ∧ s.chain = [globalScope] ∧
      CallWith.Captured.code s = some ([.object 2 true,environment,globalScope],z) ∧
      CallWith.read s.heap 0 "a" = some x ∧ CallWith.read s.heap 1 "a" = some y := by
  obtain ⟨s,ran,rest⟩ := CallWith.Captured.nesting x y z tag
  exact ⟨s,trace_iff.mpr ((nested_eq tag _).trans ran),rest⟩

def catchStart (x y : V) : Option V → State
  | none => fresh x y
  | some z => nested x y z

def setup (tag : V) (third : Option V) (inside : Bool) :=
  match third with
  | some _ => normal (caught (nestedAbrupt tag))
  | none =>
    if inside then (normal (withName globalScope (caught (abrupt tag)))).bind fun _ => failedDelete
    else normal (caught (withName globalScope (abrupt tag)))

def catchAndCall (tag : V) (third : Option V) (inside : Bool) :=
  (setup tag third inside).bind fun _ =>
  (normal destination).bind fun _ => result

theorem catch_eq (x y tag third inside) :
    view (catchAndCall tag third inside) (catchStart x y third) =
      CallWith.Captured.run x y tag third inside := by
  have last : ∀ s, view ((normal destination).bind fun _ => result) s = (do
      let t ← WithCapture.normal CallWith.Captured.destination s
      CallWith.getResult t) := by
    intro s; rw [next,normal_eq destination_eq]
    exact continue_eq result_eq
  rw [catchAndCall,next]
  cases third with
  | some z =>
    rw [setup,normal_eq (caught_eq (nested_eq _)),CallWith.Captured.run]
    exact continue_eq last
  | none =>
    rw [setup,CallWith.Captured.run]
    cases inside with
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte]
      rw [normal_eq (caught_eq (withName_eq (abrupt_eq _) _))]
      exact continue_eq last
    | true =>
      rw [ite_eq_left rfl,ite_eq_left rfl,store_then,
        normal_eq (withName_eq (caught_eq (abrupt_eq _)) _)]
      have assoc (a : Option State) (b : State → Option State) (f : State → Option V) :
          ((a >>= b) >>= f) = (a >>= fun t => b t >>= f) := by cases a <;> rfl
      rw [assoc]
      apply continue_eq; intro t
      rw [failed_eq]
      exact continue_eq last

end JsProof.Test262.CallWithComposition

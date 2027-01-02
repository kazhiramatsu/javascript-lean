import FlowCallWithRebind

/-!
The first call sees the old object's a, the second the new object's b.
A third object becomes the active with receiver but cannot change
the captured binding of the second closure.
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

open CallWith.Captured (prior)

def readCall : Block := (call "__func").bind fun v => .done (.normal (some v))

def captureResult : Action := fun s => do
  let (x,t) ← WithCapture.call "__func" s
  pure (.normal (some x),⟨s.chain,t⟩)

theorem readCall_eq (s) : effect readCall s = captureResult s := by
  rw [readCall,with_step (call_eq _),captureResult];rfl

def lastCall (a c p q : V) : Code State (List V) :=
  (inStore fun _ => Flow.OrdinaryAccess.fresh {properties := [data "a" a,data "b" c]}).bind fun id =>
  (under (.object id) readCall).bind fun
  | .normal (some r) => .done [str "undefined",p,q,r]
  | _ => .blocked "empty or abrupt third call"

theorem lastCall_eq (a c p q) (s : State) :
    view (lastCall a c p q) s = (do
      let (id,v) := s.heap.allocate {properties := [data "a" a,data "b" c]}
      let (.normal (some r),_) ← WithCapture.under (.object id) captureResult ⟨s.chain,v⟩ | none
      pure [str "undefined",p,q,r]) := by
  have alloc (o : Object) : effect (Flow.OrdinaryAccess.fresh o) s.heap = some (s.heap.allocate o) := rfl
  rw [lastCall,after,inStore_eq,alloc]
  dsimp only [Option.map,Option.bind,Bind.bind,saved]
  rw [after,under_eq readCall_eq]
  apply continue_eq;rintro ⟨out,u⟩
  cases out with
  | normal v => cases v <;> rfl
  | _ => rfl

def twice (z w a c : V) : Code State (List V) :=
  firstVersion.bind fun _ =>
  (call "__func").bind fun p =>
  (secondVersion z w).bind fun _ =>
  (call "__func").bind (lastCall a c p)

theorem twice_eq (x b y z w a c) :
    view (twice z w a c) (prior x b y) = CallWith.Captured.twice x b y z w a c := by
  rw [twice,next,first_eq,CallWith.Captured.twice]
  apply continue_eq;intro s
  rw [using_view (call_eq _)]
  apply continue_eq;rintro ⟨p,h⟩
  rw [next,second_eq]
  apply continue_eq;intro t
  rw [using_view (call_eq _)]
  apply continue_eq;rintro ⟨q,u⟩
  exact lastCall_eq a c p q ⟨t.chain,u⟩

end JsProof.Test262.CallWithComposition

import FlowCallWithCallee
import FlowCallWithMembership

/-!
The four lookups inspect the global, the first actual and the returned
arguments object in the projected heap. Additional reads are isolated
and do not replace the caller's state.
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

def peek (x : Code State A) : Code State A := .read fun s =>
  (isolate s x).bind fun r => .done r.1

theorem peek_eq (x : Code State A) (s) : effect (peek x) s =
    (view x s).map fun a => (a,s) := by
  rw [peek,effect,sequence,isolate_eq,view]
  cases effect x s <;> rfl

def argumentRead (name : String) :=
  (load name globalScope).bind fun v => .read fun t => .done (v,t.heap)

theorem argumentRead_eq (name s) :
    view (argumentRead name) s = WithCapture.load name globalScope s := by
  rw [argumentRead,using_view (load_eq _ _)]
  cases WithCapture.load name globalScope s <;> rfl

def observe (h : Store) (i : ObjectId) :=
  (read h 0 "callee").bind fun a =>
  (read h 2 "callee").bind fun b =>
  (read h i "callee").bind fun c =>
  (read h 0 "b").bind fun d => .done [a,b,c,d]

theorem observe_eq (h i s) : view (observe h i) s = (do
    pure [← CallWith.read h 0 "callee",← CallWith.read h 2 "callee",
      ← CallWith.read h i "callee",← CallWith.read h 0 "b"]) := by
  rw [observe]
  repeat (rw [peeking (read_eq ..)];apply continue_eq; intro)
  rfl

def afterCall :=
  (peek (argumentRead "__obj")).bind fun
    | (.object 2,h) => (peek result).bind fun
      | .object i => observe h i
      | _ => .blocked "missing result"
    | _ => .blocked "different first actual"

def invokeStart (named : Bool) (a b : V) : State :=
  ⟨[globalScope],CallWith.Callee.initial named a b⟩

def calleeRun (named : Bool) (x : V) :=
  (normal (save (invoke named x))).bind fun _ => afterCall

theorem calleeRun_eq (named x y z) : view (calleeRun named z) (invokeStart named x y) =
    CallWith.Callee.run named x y z := by
  rw [calleeRun,next,normal_eq (save_eq (invoke_eq _ _)),CallWith.Callee.run,CallWith.Callee.after]
  apply continue_eq;intro s
  rw [afterCall,peeking (peek_eq ..),argumentRead_eq]
  apply continue_eq;rintro ⟨v,h⟩
  cases v with
  | object i =>
    match i with
    | 0 | 1 | _+3 => rfl
    | 2 =>
      change view ((peek result).bind fun
        | .object i => observe h i
        | _ => .blocked "missing result") s = _
      rw [peeking (peek_eq ..),result_eq]
      apply continue_eq; intro r
      cases r with
      | object j => exact observe_eq h j s
      | _ => rfl
  | _ => rfl

theorem distinct (named callee payload next) :
    ∃ s o, Trace (normal (save (invoke named next))) (invokeStart named callee payload) () s ∧
      s.heap.node 1 = some o ∧ o.own (key "callee") = some (.data next true false true) ∧
      o.own (Objects.Assign.indexKey 0) = some (.fresh (.object 2)) ∧
      o.own (.symbol 0) = some (.data (.object 5) true false true) ∧
      o.own (.symbol 1) = none ∧ CallWith.read s.heap 2 "callee" = some payload ∧
      CallWith.getResult s = some (.object 1) ∧ s.chain = [globalScope] := by
  obtain ⟨s,o,work,post⟩ := CallWith.Callee.own_changed named callee payload next
  exact ⟨s,o,store_trace.mpr ((normal_eq (save_eq (invoke_eq _ _)) _).trans work),post⟩

end JsProof.Test262.CallWithComposition

import FlowWithCaptureMutation
import FlowFunctionResolutionCase
import Test262CallWith

/-!
An unresolved assignment resolves before its right-hand side, then
publishes to a new sloppy global using the returned heap. A blocked or
abrupt evaluation cannot create that global.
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

def save (x : Code State V) : Block := .read fun s =>
  (isolate s.heap (WithEvalComposition.resolve (ctx "result") s.chain)).bind fun
  | (.normal none,h) => .write ⟨s.chain,h⟩ <| x.bind fun v =>
      (inStore fun _ => WithEvalComposition.set (ctx "result") globalScope v).bind fun r =>
        .done (.normal (some r))
  | _ => .blocked "result already bound"

theorem save_eq {x f} (law : Models x f) (s) : effect (save x) s = CallWith.save f s := by
  rw [save,effect,sequence,isolate_eq,WithEvalComposition.resolve_eq,CallWith.save]
  cases Env.resolve (ctx "result") s.heap s.chain with
  | none => rfl
  | some result =>
    rcases result with ⟨(_|_)|_|_,h⟩ <;> try rfl
    dsimp only [Bind.bind,Option.bind,Option.map]
    rw [effect,with_step law]
    apply continue_eq;rintro ⟨y,t⟩
    dsimp only
    rw [sequence,inStore_eq,WithEvalComposition.set,sequence,WithEvalComposition.put_eq]
    cases Env.write (ctx "result") t globalScope y with
    | none => rfl
    | some z => rcases z with ⟨out,u⟩;cases out <;> rfl

theorem publication {x : Code State V} {f out} (law : Models x f) (ok : Trace (save x) s out t) :
    ∃ h v u, Trace (WithEvalComposition.resolve (ctx "result") s.chain) s.heap (.normal none) h ∧
      Trace x ⟨s.chain,h⟩ v ⟨s.chain,u⟩ ∧
      Trace (WithEvalComposition.put (ctx "result") globalScope v) u (.normal ()) t.heap ∧
      out = .normal (some v) ∧ t.chain = s.chain := by
  obtain ⟨h,v,u,found,ran,wrote,last⟩ := CallWith.resolution ((save_eq law s).symm.trans
    (trace_iff.mp ok))
  refine ⟨h,v,u,trace_iff.mpr ((WithEvalComposition.resolve_eq ..).trans (Env.resolve_iff.mpr found)),
    ?_,trace_iff.mpr ((WithEvalComposition.put_eq ..).trans wrote),last⟩
  rw [Trace,trace_iff,law _,ran];rfl

def withName (owner : Record) (body : Block) :=
  (load "__obj" owner).bind fun base => under base body

theorem withName_eq {x : Block} (law : ∀ s, effect x s = op s) (owner s) :
    effect (withName owner x) s = CallWith.withName owner op s := by
  rw [withName,with_step (load_eq _ _),CallWith.withName]
  apply continue_eq;rintro ⟨base,h⟩
  exact under_eq law base _

def result := load "result" globalScope

theorem result_eq (s) : view result s = CallWith.getResult s := by
  rw [view,result,load_eq _ _,CallWith.getResult]
  cases WithCapture.load "result" globalScope s <;> rfl

theorem using_view {x : Code State A} {f} (law : Models x f)
    (k : A → Code State B) (s) :
    view (x.bind k) s = (f s >>= fun r => view (k r.1) ⟨s.chain,r.2⟩) := by
  rw [view,with_step law]
  cases f s <;> rfl

end JsProof.Test262.CallWithComposition

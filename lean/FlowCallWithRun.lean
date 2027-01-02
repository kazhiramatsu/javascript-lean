import FlowCallWithReturn
import FlowCallWithCatch
import FlowCallWithTwice

/-!
All forms run on the same machine. A repeated report uses a single
store through the two assignments and the later calls. The arbitrary
spelling witnesses are supplied separately from the syntax.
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

open CallWith.Captured (fresh small prior)

def one (x : Code State V) := x.bind fun y => .done [y]

theorem one_eq (x s) : view (one x) s = CallWith.singleton (view x s) := by
  rw [one,after,CallWith.singleton,view]
  cases effect x s <;> rfl

def seed : CallWith.Program → State
  | .transfer retn m => CallWith.Exit.initial retn (string m.outer) (num m.n)
  | .callee named x y .. => invokeStart named (num x) (string y)
  | .placement inside x y _ => if inside then small (num x) (num y) else fresh (num x) (num y)
  | .caught _ x y z .. => catchStart (num x) (num y) (z.map num)
  | .replace x y .. | .membership x y => fresh (num x) (num y)
  | .twice p => prior (num p.x) (string p.b) (num p.y)

def run (a b : Text) : CallWith.Program → Code State (List V)
  | .transfer retn m => exitRun retn (string m.old) (string m.current) (string m.next)
  | .callee named _ _ z .. => calleeRun named (num z)
  | .placement inside .. => one (place inside)
  | .caught inner _ _ z tag _ => one (catchAndCall (num tag) (z.map num) inner)
  | .replace _ _ z _ => one ((change (num z)).bind fun _ => result)
  | .membership .. => membership a b
  | .twice p => twice (num p.z) (string p.w) (num p.a) (string p.c)

theorem run_eq (a b p) : view (run a b p) (seed p) = CallWith.execute a b p := by
  cases p <;> rw [run,seed,CallWith.execute]
  · exact exitRun_eq ..
  · exact calleeRun_eq ..
  · rw [one_eq,place_eq]
  · rw [one_eq,catch_eq]
  · rw [one_eq,replacement_eq]
  · exact membership_eq ..
  · exact twice_eq ..

theorem run_iff {a b p xs} :
    (∃ t, Trace (run a b p) (seed p) xs t) ↔ CallWith.execute a b p = some xs :=
  (view_iff (p := ⟨State,seed p,run a b p⟩)).trans (by rw [CasePlan.view,run_eq])

theorem continuation {a b p} {k : List V → Code State A} {out} :
    Trace ((run a b p).bind k) (seed p) out t ↔
      ∃ u, Trace (run a b p) (seed p) p.actual u ∧ Trace (k p.actual) u out t :=
  FunctionResolutionComposition.follows (p := ⟨State,seed p,run a b p⟩)
    ((run_eq a b p).trans (CallWith.runs ..))

end JsProof.Test262.CallWithComposition

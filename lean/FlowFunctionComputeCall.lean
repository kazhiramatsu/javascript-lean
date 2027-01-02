import FlowFunctionResolutionCase
import Test262FunctionCompute

/-!
Every recursive frame is fresh. Its outer scope resolves the self-reference
before subtraction, and its own argument is available after the callee
returns. The VM exposes the exact depth criterion for arbitrary closures.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionComputeComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Object ObjectId Heap)
open Values (Number Text)
open GeneratorMeta (V num key str flag)
open FunctionReturn (Frame enter)
open FunctionResolution (string)
open FunctionResolutionComposition (CasePlan view view_iff after next peeking accessing fetching seeing some_bind)
open FunctionCompute (Agrees)
open FunctionCompute.Recursive (Form Closure Answer point smaller finish prepare exactAt target)
variable {A B S W : Type} {p : FunctionCompute.Program} {strict : Bool} {form : Form}

def localRun (s : S) (x : Code S A) : Code W A :=
  (isolate s x).bind fun r => .done r.1

theorem local_eq (s : S) (x : Code S A) (w : W) :
    effect (localRun s x) w = (view x s).map fun a => (a,w) := by
  rw [localRun,sequence,isolate_eq,view]
  cases effect x s <;> rfl

theorem local_view (s : S) (x : Code S A) (w : W) : view (localRun s x) w = view x s :=
  seeing (local_eq ..)

def call (c : Closure) : Nat → Number → Code Frame Answer
  | 0,_ => .blocked "no remaining recursive frame"
  | k+1,x => .read fun f =>
    if c.test x then .done ⟨c.baseValue x,1⟩ else
      require (f.get c.form.target = some (.object c.id)) <|
        fetch (smaller x) fun y =>
          (localRun (c.activation y) (call c k y)).bind fun r =>
            .read fun active =>
              require (active.get "arg" = some (point x)) (fetch (finish r x) .done)

theorem call_eq (c : Closure) (fuel x) :
    view (call c fuel x) (c.activation x) = FunctionCompute.Recursive.call c fuel x := by
  induction fuel generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [call,FunctionCompute.Recursive.call,view,effect]
    by_cases stop : c.test x
    · rw [ite_eq_left stop,ite_eq_left stop];rfl
    rw [ite_eq_right stop,ite_eq_right stop]
    change view (require _ _) _ = _
    rw [Closure.recurse]
    by_cases hit : (c.activation x).get c.form.target = some (.object c.id)
    · rw [require,ite_eq_left hit,FunctionCompute.Recursive.enabled hit,some_bind,fetching]
      apply continue_eq;intro y
      rw [peeking (local_eq ..),ih]
      apply continue_eq;intro r
      rw [view,effect,require,ite_eq_left (FunctionCompute.Recursive.local_first c x).1]
      cases finish r x <;> rfl
    · rw [require,ite_eq_right hit,guard,ite_eq_right hit];rfl

theorem call_iff {c : Closure} {fuel x r} {w t : W} :
    Trace (localRun (c.activation x) (call c fuel x)) w r t ↔
      FunctionCompute.Recursive.Returns c x r ∧ r.depth ≤ fuel ∧ w = t := by
  rw [Trace,trace_iff,local_eq,call_eq]
  constructor
  · cases hit : FunctionCompute.Recursive.call c fuel x with
    | none => intro no; cases no
    | some a =>
      intro ok; cases ok
      obtain ⟨tr,le⟩ := FunctionCompute.Recursive.call_iff.mp hit
      exact ⟨tr,le,rfl⟩
  · rintro ⟨tr,le,rfl⟩
    rw [FunctionCompute.Recursive.call_iff.mpr ⟨tr,le⟩]; rfl

end JsProof.Test262.FunctionComputeComposition

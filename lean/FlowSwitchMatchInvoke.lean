import FlowSwitchMatchBody
import FlowLinearIsolate
import Test262SwitchMatchCheck

/-!
Invoke the switch with a fresh local cell and retain both the selector
state and the assignment result. A saved call result is read from the
post-call store before comparison with the expected integer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.SwitchMatchComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open SwitchMatch (V Term Key numeric)
open TryFlowComposition (Implements Block)
open GeneratorMeta (strict)
variable {s t : World} {v : V} {k : Key} {r : TryFlow.Result Atom}
open SwitchMatch (Body Clause Simple)
open TryLoopComposition (build builds)
open SwitchMatch (Probe Run)
variable {f : SwitchMatch.Function} {n : Int} {x y : SwitchMatch.Run} {q : Probe} {qs rs : List Probe} {p : SwitchMatch.Program}

def obtainResult : TryFlow.Result Atom → Code World Int
  | .normal _ => .read fun s =>
    fetch (s.cells.integer .i) fun n => insist (TryLoop.fits n) (.done n)
  | _ => .blocked "abrupt switch"

def invoke (f : SwitchMatch.Function) (x : V) : Code World Int :=
  insist (decide (f.init ≤ 2^53)) <|
    .read fun s => .write (f.start s) ((dispatch x f.cs).bind obtainResult)

theorem invoke_eq (f : SwitchMatch.Function) (x : V) (s : World) :
    effect (invoke f x) s = f.invoke x s := by
  rw [invoke,test,SwitchMatch.Function.invoke]
  apply continue_eq; intro _
  rw [effect,effect,sequence,dispatch_eq x f.cs]
  apply continue_eq; rintro ⟨out,w⟩
  cases out with
  | normal slot =>
    dsimp only
    rw [obtainResult,effect]
    apply lookup_eq; intro result; rw [test]; rfl
  | _ => rfl

theorem invoke_iff : Trace (invoke f v) s n t ↔ SwitchMatch.Called f v s n t := by
  rw [Trace,trace_iff,invoke_eq,SwitchMatch.invoke_iff]

theorem accurate (call : Trace (invoke f v) s n t) :
    SwitchMatch.Frame s t ∧ TryLoop.Accurate (.ofNat f.init) ∧ TryLoop.Accurate n :=
  (invoke_iff.mp call).exact

def observe (q : Probe) (n : Int) : Code SwitchMatch.Run Unit :=
  .read fun s =>
    .write (q.record n s.world s.stored) <|
      .read fun t => fetch (q.observed t n) fun value =>
        insist (decide (value = .ofNat q.expected)) (.done ())

def step (f : SwitchMatch.Function) (q : Probe) : Code SwitchMatch.Run Unit :=
  .read fun s =>
    (isolate s.world ((term q.arg).bind (invoke f))).bind fun result =>
      .write {s with world := result.2} (observe q result.1)

theorem step_eq (f : SwitchMatch.Function) (q : Probe) (s : SwitchMatch.Run) :
    store (step f q) s = q.step f s := by
  rw [step,store_read,store_bind,isolate_eq,sequence,term_eq,Probe.step]
  cases q.arg.eval s.world with
  | none => rfl
  | some a =>
    dsimp only [Option.map,Bind.bind,Option.bind]
    rw [invoke_eq]
    cases f.invoke a s.world with
    | none => rfl
    | some result =>
      obtain ⟨n,t⟩ := result
      dsimp only
      rw [store_write,observe,store_read,store_write,store_read]
      dsimp only
      rw [SwitchMatch.operand,fetch,store_test]; rfl

theorem step_iff : Trace (step f q) x () y ↔ SwitchMatch.Verified f q x y := by
  rw [Trace,store_trace,step_eq,SwitchMatch.step_iff]

end JsProof.Test262.SwitchMatchComposition

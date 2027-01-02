import JSourcePushRepeatTrace
import JSourcePushGetterAgreement

/-! Replay the same push getter on the resulting Test262 heap, including its strict length update. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding readDescriptor
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script.Global Typed.Invariant.Script.GetSteps
open Typed.Invariant.Control Typed.Routing
open Restore (readDescriptor)

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st post : E .t_state} {cx : E .t_execution_ctx}
  {out : E .t_out} {i : Nat} {word : Text} {strict dot : Bool}
  {key : E .t_string} {e : E .t_expr} {l : E .t_object_loc}
  {desc : Descriptor} {x : E .t_value} {v : Objects.Value}

open Typed.Invariant.Script
open Typed.Invariant.Script.PushSteps
open Switch (Exact)
open JsProof.Test262
set_option exponentiation.threshold 4096

theorem Push.modern_again :
    Objects.ArrayUpdate.invoke EditScripts.ops Push.written Push.request EditScripts.budget =
      some Push.editAnswer := by rfl

theorem Push.more_steps :
    ∃ n, Objects.ArrayUpdate.Executes EditScripts.ops Push.written Push.request Push.editAnswer n ∧
      n ≤ EditScripts.budget :=
  Objects.ArrayUpdate.invoke_iff.mp Push.modern_again

theorem Push.modern_repeated_get (otherwise : Objects.Calls EditScripts.State) :
    Objects.Get (Push.instrument otherwise) Push.written Push.childId (.string Push.xKey)
      (.object Push.childId) 2 Push.editAnswer := by
  have action : Push.instrument otherwise (EditScripts.slot (.ends .push))
      (.object Push.childId) [] Push.written = Push.editAnswer := by
    unfold Push.instrument
    rw [ite_eq_left rfl]
    change (Objects.ArrayUpdate.invoke EditScripts.ops Push.written Push.request
      EditScripts.budget).getD _ = _
    rw [Push.modern_again]
    rfl
  rw [← action]
  apply Objects.get_iff.mpr
  rfl

def Push.modernState : Nat → EditScripts.Realm
  | 0 => Push.graph
  | _+1 => Push.written

def Push.ModernTrace (other : Objects.Calls EditScripts.State)
    (states : Nat → EditScripts.Realm) (values : Nat → Objects.Completion Objects.Value) :=
  states 0 = Push.graph ∧ ∀ k, ∃ fuel,
    Objects.Get (Push.instrument other) (states k) Push.childId (.string Push.xKey)
      (.object Push.childId) fuel (values k,states (k+1))

theorem Push.modern_trace (other : Objects.Calls EditScripts.State) :
    Push.ModernTrace other Push.modernState (fun _ => .normal Push.zeroValue) := by
  refine ⟨rfl,?_⟩
  intro k
  cases k with
  | zero => exact ⟨2,Push.modern_get other⟩
  | succ => exact ⟨2,Push.modern_repeated_get other⟩

theorem Push.modern_trace_iff (other : Objects.Calls EditScripts.State)
    (states : Nat → EditScripts.Realm) (values : Nat → Objects.Completion Objects.Value) :
    Push.ModernTrace other states values ↔
      states = Push.modernState ∧ values = (fun _ => .normal Push.zeroValue) := by
  constructor
  · rintro ⟨first,runs⟩
    have agree (k : Nat) (h : states k = Push.modernState k) :
        values k = .normal Push.zeroValue ∧ states (k+1) = Push.modernState (k+1) := by
      obtain ⟨_,a⟩ := runs k
      obtain ⟨_,b⟩ := (Push.modern_trace other).2 k
      rw [h] at a
      exact Prod.mk.inj (a.deterministic b)
    have same (n : Nat) : states n = Push.modernState n := by
      induction n with
      | zero => exact first
      | succ k ih => exact (agree k ih).2
    exact ⟨funext same,funext fun k => (agree k (same k)).1⟩
  · rintro ⟨rfl,rfl⟩
    exact Push.modern_trace other

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Push.modern_again
#print axioms JsProof.JSCert.Source.Push.more_steps
#print axioms JsProof.JSCert.Source.Push.modern_repeated_get
#print axioms JsProof.JSCert.Source.Push.modern_trace
#print axioms JsProof.JSCert.Source.Push.modern_trace_iff

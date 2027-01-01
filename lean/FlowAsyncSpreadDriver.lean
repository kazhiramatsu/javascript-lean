import FlowAsyncSpreadReaction
import FlowAsyncEdgePlan
import FlowAsyncEdgePromise
import Test262AsyncSpreadRules

/-!
Record a reaction only after its handler succeeds. The resulting plan
uses the same FIFO for awaiting yielded values, handoff and observation.
The independent promise semantics sees exactly these jobs in this order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncSpreadComposition
open AsyncSpread
open Flow.Linear (Code effect machine expansion fetch insist isolate)
open Flow (Runs)

def handle (p : Client) (fresh : Nat) (d : Data) (j : Job) : Code World Output :=
  (reaction p fresh d j).bind fun out =>
    .done ({out.1 with path := d.path ++ [j.1]},out.2)

theorem handle_eq (p : Client) (fresh : Nat) (d : Data) (j : Job) (w : World) :
    effect (handle p fresh d j) w = (record p fresh d j).map (fun out => (out,w)) := by
  rw [handle,Flow.Linear.sequence,reaction_eq,record]
  rcases dispatch p fresh d j with _|⟨next,ops⟩ <;> rfl

def plans (p : Client) : AsyncEdgeComposition.Plans p.driver :=
  ⟨start p,handle p,start_eq p,handle_eq p⟩

abbrev implementation (p : Client) := (plans p).implementation
abbrev Trace (p : Client) := (implementation p).Trace

variable {p : Client} {first last : World} {jobs : List Job} {helper : Bool}

theorem trace_iff : Trace p first jobs last ↔ AsyncEdge.Execution p.driver first jobs last :=
  (implementation p).trace_iff

theorem conforms_iff :
    (∃ s t, Trace p s jobs t) ↔ PromiseSpec.Conforms (rules p) jobs :=
  (implementation p).conforms_iff (AsyncSpread.implements p)

theorem post (x : Trace p first jobs last) : AsyncSpread.Post p first last jobs :=
  consequence (trace_iff.mp x)

theorem budget (x : Trace p first jobs last) (fuel : Nat) :
    p.driver.run fuel = some last ↔ p.scene.order.length ≤ fuel :=
  exact_fuel (trace_iff.mp x) fuel

def Passes (p : Client) (helper : Bool) : Prop :=
  p.compareHelper = helper ∧ ∃ s jobs t, Trace p s jobs t

theorem passes_iff : Passes p helper ↔ p.Passes helper := by
  constructor
  · rintro ⟨mode,s,js,t,h⟩
    exact ⟨mode,s,js,t,trace_iff.mp h⟩
  · rintro ⟨mode,s,js,t,h⟩
    exact ⟨mode,s,js,t,trace_iff.mpr h⟩

theorem check_iff : p.check helper = true ↔ Passes p helper :=
  AsyncSpread.Program.check_iff.trans passes_iff.symm

end JsProof.Test262.AsyncSpreadComposition

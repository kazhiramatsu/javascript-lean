import FlowTryCompletionBlock
import FlowLinearQuery
import FlowSeries

/-!
Only continuing reaches the guard after executing the body. The VM
records that difference in the number of loop requests, including the
case where the old statement list must not fill a missing result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TryCompletionComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open TryFlowComposition (Block Implements follow protect)
open Values (Datum)
open GeneratorMeta (V)
open TryCompletion (Attempt Transfer Probe base xKey hooks)
variable {s t : World} {q : Probe} {r : TryFlow.Result V}

open TryLoopComposition (Actions Models Execution pump pump_eq)

def actions (p : Script) : Actions World V := ⟨.done false,block p,.done ()⟩

theorem model (p : Script) : Models (actions p) p.loop :=
  ⟨fun _ => rfl,block_eq p,fun _ => rfl⟩

theorem loop_count (p : Script) :
    Execution (actions p) p.transfer.confirms false .undef {} p.out :=
  (TryLoopComposition.execution_iff (model p)).mpr (TryCompletion.count p)

def run (p : Script) (fuel : Nat) : Block World V :=
  follow (value p.lead) (pump (actions p) fuel false .undef)

theorem run_eq (p : Script) :
    effect (run p 2) {} = p.run :=
  followed (a := TryFlow.value (.primitive p.lead)) (x := value p.lead)
    (y := pump (actions p) 2 false .undef)
    (b := p.loop.run 2 false .undef)
    (fun _ => rfl) (pump_eq (model p) 2 false .undef) {}

theorem run_iff {p : Script} : Trace (run p 2) {} r t ↔ p.run = some (r,t) := by
  rw [Trace,trace_iff,run_eq]

theorem threshold (p : Script) (n : Nat) :
    effect (run p n) {} = if p.transfer.confirms ≤ n then some p.out else none := by
  rw [run,follow,sequence]
  change effect ((pump (actions p) n false .undef).bind
    fun last => .done (last.fill (.primitive p.lead))) {} = _
  rw [sequence,pump_eq (model p),TryCompletion.budget]
  by_cases h : p.transfer.confirms ≤ n
  · rw [ite_eq_left h]; rfl
  · rw [ite_eq_right h]; rfl

theorem no_leak (p : Script) (h : p.carry = none) :
    Trace (run p 2) {} (.normal (some .undef)) ⟨p.body.catches,false⟩ :=
  run_iff.mpr (TryCompletion.no_leak p h)

def probe (q : Probe) : Query.Op Unit :=
  fetch (WhileEval.decode q.input) fun ts =>
    fetch (TryCompletion.inner ts) fun code =>
      (isolate {} (run code 2)).bind fun
        | (.normal (some (.primitive d)),_) => insist (Harness.same d q.want) (.done ())
        | _ => .blocked "expected a primitive completion"

theorem probe_eq (q : Probe) :
    Query.eval (probe q) = q.evaluate.bind fun b => if b then some () else none := by
  rw [probe,Query.lookup,TryCompletion.Probe.evaluate]
  cases WhileEval.decode q.input with
  | none => rfl
  | some ts =>
    dsimp only [Bind.bind,Option.bind]
    rw [Query.lookup]
    cases TryCompletion.inner ts with
    | none => rfl
    | some p =>
      dsimp only [Bind.bind,Option.bind]
      rw [Query.bind,Query.run,run_eq,TryCompletion.result]
      change Query.eval (insist (Harness.same p.answer q.want) (.done ())) =
        if Harness.same p.answer q.want then some () else none
      cases Harness.same p.answer q.want <;> rfl

end JsProof.Test262.TryCompletionComposition

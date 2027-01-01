import FlowPromiseFlowClose
import Test262PromiseFlowStop

/-!
The first failed action determines both the abrupt value and whether the
iterator is still live. Native rejection writes slot zero. A user reject
callback writes the program counter instead.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseFlowComposition
open PromiseFlow
open AsyncPromiseIter (Ledger)
open Flow.Linear (Code effect machine expansion store fetch insist isolate)

def pull : Stage → Recording (Cause × Bool)
  | .done _ => record [.done] (.saved,true)
  | .value => record [.done,.value] (.saved,true)
  | .complete => record [.done,.capabilityResolve] (.testError,true)
  | .resolve e => record [.done,.value,.resolve 0] (e,false)
  | .thenRead => record [.done,.value,.resolve 0,.getThen 0] (.testError,false)
  | .thenCall => record [.done,.value,.resolve 0,.getThen 0,.thenCall 0] (.testError,false)

theorem pull_eq (stage : Stage) (log : Log) :
    effect (pull stage) log = some ((stage.attempt.why,stage.attempt.done),
      log ++ stage.attempt.effects) := by
  cases stage <;> rw [pull,record_eq] <;> rfl

def stop (s : Stop) : Recording Cause :=
  (notes ([.construct,.getResolve,.acquire,.step] ++ effective s.countNext .next)).bind fun _ =>
    (pull s.stage).bind fun p =>
      (emit (.poison p.1)).bind fun _ =>
        (finish p.2 s.cleanup (.thrown p.1)).bind fun answer =>
          match answer with
          | .normal => .blocked "the incoming throw was lost"
          | .thrown e => record [.capabilityReject e] e

theorem stop_eq (s : Stop) :
    effect (stop s) [] = some (s.stage.attempt.why,
      s.before ++ (if s.stage.live then s.cleanup.inner.2 else []) ++
        [.capabilityReject s.stage.attempt.why]) := by
  rw [stop,Flow.Linear.resume,notes_eq]
  dsimp only [Option.bind_eq_bind,Option.bind,List.nil_append]
  rw [Flow.Linear.sequence,pull_eq]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [Flow.Linear.resume,show ∀ e log, store (emit e) log = some (log ++ [e]) from
    fun _ _ => rfl]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [Flow.Linear.sequence,finish_eq,preserve_throw]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [record_eq,s.stage.done_bit.2]
  cases s.stage.live <;> rfl

def reserveFor : Stage → AsyncLedger.Step Unit
  | .thenRead | .thenCall => AsyncLedger.allocate false
  | _ => AsyncLedger.alloc

theorem reserve_eq (stage : Stage) :
    store (reserveFor stage) {} = some stage.reserve := by cases stage <;> rfl

def conclude (custom : Bool) (p : Cause × Log) (w : Ledger) : TrialCode Report :=
  if custom then
    (isolate p.2 (notes [.write .reject,.returned])).bind fun t =>
      .done {trace := t.2}
  else
    (isolate w (AsyncLedger.settle 0 (.rejected p.1.value))).bind fun t =>
      .done {trace := p.2 ++ [.returned],native := true,world := t.2}

def stopped (s : Stop) : TrialCode Report :=
  (isolate ({} : Ledger) (if s.stage.custom then .done () else reserveFor s.stage)).bind fun ledger =>
    (isolate [] (stop s)).bind fun p => conclude s.stage.custom p ledger.2

theorem initial_eq (s : Stop) :
    store (if s.stage.custom then .done () else reserveFor s.stage) {} =
      some (if s.stage.custom then {} else s.stage.reserve) := by
  cases s.stage.custom with
  | true => rfl
  | false => exact reserve_eq _

theorem stopped_eq (s : Stop) :
    effect (stopped s) () = s.run.map (fun r => (r,())) := by
  rw [stopped,Flow.Linear.sequence,Flow.Linear.isolate_eq,Flow.Linear.store_effect,
    initial_eq,s.normal_form]
  dsimp only [Option.bind_eq_bind,Option.bind,Option.map]
  rw [Flow.Linear.sequence,Flow.Linear.isolate_eq,stop_eq]
  dsimp only [Option.bind_eq_bind,Option.bind,Option.map]
  rw [conclude]
  cases s.stage.custom with
  | true =>
    rw [ite_eq_left rfl,Flow.Linear.sequence,Flow.Linear.isolate_eq,
      Flow.Linear.store_effect,notes_eq]; rfl
  | false =>
    rw [ite_eq_right (by decide),Flow.Linear.sequence,Flow.Linear.isolate_eq,
      Flow.Linear.store_effect,AsyncLedger.settle_eq]
    rw [ite_eq_right (by decide)]
    rw [Async.State.settle_pending s.stage.allocated.1 _ rfl]
    rfl

end JsProof.Test262.PromiseFlowComposition

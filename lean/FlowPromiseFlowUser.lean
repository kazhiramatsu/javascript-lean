import FlowPromiseFlowOrder
import FlowPromiseExecutorBody
import Test262PromiseFlowUser

/-!
Use the native capability-executor plan to initialize both callbacks.
An overridden resolve chooses the receiver for then. The species getter
is a distinct operation and would throw if the path reached it.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseFlowComposition
open PromiseFlow
open AsyncPromiseIter (Ledger)
open Flow.Linear (Code effect machine expansion store fetch insist isolate)

theorem emit_eq (e : Event) (log : Log) : store (emit e) log = some (log ++ [e]) := rfl

def cancel (reason : Cause) : Recording Unit :=
  (emit (.poison reason)).bind fun _ =>
    (finish false .missing (.thrown reason)).bind fun result =>
      match result with
      | .thrown why => emit (.capabilityReject why)
      | .normal => .blocked "a thrown completion is required"

theorem cancel_eq (reason : Cause) (log : Log) :
    store (cancel reason) log = some (log ++ rejectOpen reason) := by
  rw [cancel,Flow.Linear.store_then,emit_eq]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [Flow.Linear.store_bind,finish_eq]
  change some (((log ++ [.poison reason]) ++ [.getReturn]) ++ [.capabilityReject reason]) = _
  rw [List.append_assoc,List.append_assoc]
  rfl

def consumeOne (resolver : Resolver) : Recording Unit :=
  (notes [.value,.resolve 0]).bind fun _ =>
    match resolver.call with
    | .error e => cancel e
    | .ok .undef => (emit (.getThen 0)).bind fun _ => cancel .typeError
    | .ok (.reference useNew) =>
      notes [.getThen 0,.thenCall 0,.write (if useNew then .replacement else .old),.step,.done]

theorem single_eq (resolver : Resolver) (log : Log) :
    store (consumeOne resolver) log = some (log ++ single resolver) := by
  rw [consumeOne,Flow.Linear.store_then,notes_eq,single]
  cases resolver.call with
  | error e =>
    exact (cancel_eq e (log ++ [.value,.resolve 0])).trans (by rw [List.append_assoc])
  | ok output =>
    cases output with
    | undef =>
      dsimp only [Option.bind_eq_bind,Option.bind]
      rw [Flow.Linear.store_then]
      change store (cancel .typeError) _ = _
      rw [cancel_eq,List.append_assoc,List.append_assoc]
    | reference b =>
      dsimp only [Option.bind_eq_bind,Option.bind]
      rw [notes_eq,List.append_assoc]

def userRun (op : Comb) (resolver : Resolver) (nonempty : Bool) : Recording Unit :=
  (emit .construct).bind fun _ =>
    (PromiseExecutorComposition.construct capability).bind fun result =>
      insist result.error.isNone <|
        let read := access resolver .resolve
        (notes read.2).bind fun _ =>
          match read.1 with
          | .error e => notes [.capabilityReject e,.returned]
          | .ok active =>
            (notes [.acquire,.step,.done]).bind fun _ =>
              (if nonempty then consumeOne active else notes (empty op)).bind fun _ =>
                emit .returned

theorem user_eq (op : Comb) (resolver : Resolver) (nonempty : Bool) :
    store (userRun op resolver nonempty) [] = some (consume op resolver nonempty).trace := by
  rw [userRun,Flow.Linear.store_then,emit_eq]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [Flow.Linear.store_bind,PromiseExecutorComposition.construct_eq]
  dsimp only [Option.bind_eq_bind,Option.bind,access]
  rw [provided.2.2,insist,ite_eq_left (show (none : Option PromiseExecutor.Failure).isNone = true from rfl),Flow.Linear.store_then,notes_eq]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [Flow.Linear.store_then,notes_eq]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [Flow.Linear.store_then]
  cases nonempty with
  | true => rw [ite_eq_left rfl,single_eq]; rfl
  | false => rw [ite_eq_right (by decide),notes_eq]; rfl

def custom (op : Comb) (resolver : Resolver) (nonempty : Bool) : TrialCode Report :=
  (isolate [] (userRun op resolver nonempty)).bind fun p => .done {trace := p.2}

theorem custom_eq (op : Comb) (resolver : Resolver) (nonempty : Bool) :
    effect (custom op resolver nonempty) () = some (consume op resolver nonempty,()) := by
  rw [custom,Flow.Linear.sequence,Flow.Linear.isolate_eq,Flow.Linear.store_effect,user_eq]
  rfl

theorem never_species {op : Comb} {resolver : Resolver} {nonempty : Bool} {r : Report}
    (ok : Flow.Runs machine (custom op resolver nonempty) () r ()) :
    species r.trace = false ∧ access resolver .species = (.error .testError,[.getSpecies]) := by
  rw [Flow.Linear.runs_iff,custom_eq] at ok
  cases ok
  exact PromiseFlow.never_species ..

end JsProof.Test262.PromiseFlowComposition

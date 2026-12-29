import Test262PromiseDictionaryRejection
import Test262PromiseMethodCorrect

/-!
A returned native promise is observed by the source's own two callbacks and then by asyncTest. PromiseMethod owns both the FIFO queue and the host verdict. A complete run must report exactly one undefined and leave no unhandled rejection.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.PromiseDictionary
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def Expect.expr : Expect → PromiseMethod.Expr
  | .saved => .read "error"
  | .absent => .literal .undef
  | .fresh => .testError

def onReject (e : Expect) : PromiseMethod.Link :=
  .thenPair (.callback [.exit true .testError])
    (.callback [.assert (.same .argument e.expr)])

def report : PromiseMethod.Link :=
  .thenPair (.callback [.report (.literal .undef)]) .done

def attach (s : PromiseMethod.World) (id : Nat) (e : Expect) : Option PromiseMethod.World := do
  let derived ← PromiseMethod.connect s id (onReject e)
  PromiseMethod.connect derived s.fresh.dest report

def done (s : PromiseMethod.World) : Bool :=
  decide (s.verdict = .complete) && decide (s.host.reports = [Async.undef])

def Finished (s : PromiseMethod.World) : Prop :=
  PromiseMethod.Accepted s ∧ s.host.reports = [Async.undef]

theorem finished {s : PromiseMethod.World} (ok : done s = true) : Finished s := by
  obtain ⟨verdict,once⟩ := Bool.and_eq_true _ _ |>.mp ok
  exact ⟨s.verdict_iff.mp (of_decide_eq_true verdict),of_decide_eq_true once⟩

def observed (s : PromiseMethod.World) (id : Nat) (e : Expect) (fuel : Nat) : Bool :=
  (attach s id e).any (fun first => (PromiseMethod.engine.run first fuel).any done)

def Observed (s : PromiseMethod.World) (id : Nat) (e : Expect) (fuel : Nat) : Prop :=
  ∃ first jobs stop, attach s id e = some first ∧
    Reactions.Runs PromiseMethod.engine first jobs stop ∧ jobs.length ≤ fuel ∧ Finished stop

theorem observed_sound {s : PromiseMethod.World} {id e fuel}
    (ok : observed s id e fuel = true) : Observed s id e fuel := by
  unfold observed at ok
  cases setup : attach s id e with
  | none => rw [setup] at ok; cases ok
  | some first =>
    rw [setup, Option.any_some] at ok
    cases run : PromiseMethod.engine.run first fuel with
    | none => rw [run] at ok; cases ok
    | some stop =>
      rw [run,Option.any_some] at ok
      obtain ⟨jobs,steps,budget⟩ := Reactions.Engine.sound run
      exact ⟨first,jobs,stop,setup,steps,budget,finished ok⟩

theorem only_once {s : PromiseMethod.World} {id e fuel}
    (ok : Observed s id e fuel) :
    ∃ first jobs stop, attach s id e = some first ∧
      Reactions.Runs PromiseMethod.engine first jobs stop ∧
      stop.tasks.queue = [] ∧ stop.tasks.unhandled = [] ∧
      stop.host.checks = true ∧ stop.host.reports = [Async.undef] := by
  obtain ⟨first,jobs,stop,setup,steps,_,⟨q,_,_,unhandled,checks,_⟩,once⟩ := ok
  exact ⟨first,jobs,stop,setup,steps,q,unhandled,checks,once⟩

end JsProof.Test262.PromiseDictionary

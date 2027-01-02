import JModelAsyncMachine
import Test262AsyncConstructForeign

/-!
A foreign-realm trial first evaluates its scalar or fresh symbol, then
mutates the same newTarget, constructs in that heap and inspects the
resulting object. The plan works for functions and generator functions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.AsyncRealm
open Flow.Linear AsyncMachine
open Test262.AsyncConstruct.Foreign (Sample target put)
open Test262.GeneratorMeta (World)

variable {A E : Type}

def trial (make : Flow.Effect.Step World A) (read : Sample → A → World → Option E)
    (sample : Sample) : Code World E :=
  (emit fun h => sample.eval h).bind fun v =>
  (AsyncMachine.modify fun h => put h target "prototype" v).bind fun _ =>
  (Flow.Plan.action make "foreign constructor failed").bind fun a => observe (read sample a)

def transition (make : Flow.Effect.Step World A) (read : Sample → A → World → Option E)
    (s : World) (sample : Sample) : Option (World × E) := do
  let (v,h) := sample.eval s
  let t ← put h target "prototype" v
  let (a,u) ← make t
  let answer ← read sample a u
  pure (u,answer)

theorem trial_iff {make : Flow.Effect.Step World A} {read : Sample → A → World → Option E}
    {sample : Sample} {s u : World} {e : E} :
    Ends (trial make read sample) s e u ↔ transition make read s sample = some (u,e) := by
  rw [relation,runs_iff,trial,sequence,emit_effect,transition]
  generalize sample.eval s = pair
  obtain ⟨v,h⟩ := pair
  dsimp only [Option.bind_eq_bind]
  rw [Option.bind_some,sequence,AsyncMachine.modify,effect,Flow.Linear.lookup]
  dsimp only [Option.bind_eq_bind]
  cases put h target "prototype" v with
  | none => constructor <;> intro bad <;> cases bad
  | some t =>
    rw [Option.bind_some,effect,effect,Option.bind_some,sequence,Flow.Linear.action,Option.bind_some]
    dsimp only [Option.bind_eq_bind]
    cases make t with
    | none => constructor <;> intro bad <;> cases bad
    | some r =>
      obtain ⟨a,w⟩ := r
      rw [Option.bind_some,observe,effect,Flow.Linear.lookup,Option.bind_some]
      dsimp only [Option.bind_eq_bind]
      cases read sample a w <;> constructor <;> intro x <;> cases x <;> rfl

def trials (make : Flow.Effect.Step World A) (read : Sample → A → World → Option E)
    (samples : List Sample) := Flow.Events.compile (trial make read) samples

variable {make : Flow.Effect.Step World A} {read : Sample → A → World → Option E}
  {s t : World} {xs ys : List Sample} {es : List E}

theorem next {x : Sample} : Ends (trials make read (x::xs)) s es t ↔
    ∃ e u tail, transition make read s x = some (u,e) ∧
      Ends (trials make read xs) u tail t ∧ es = e :: tail := by
  rw [relation,trials,Flow.Events.cons]
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr (relation.symm.trans trial_iff) (and_congr_left fun _ => relation.symm)

theorem append : Ends (trials make read (xs ++ ys)) s es t ↔
    ∃ a u b, Ends (trials make read xs) s a u ∧ Ends (trials make read ys) u b t ∧
      es = a ++ b := Flow.Events.trace_append

theorem count (run : Ends (trials make read xs) s es t) :
    es.length = xs.length := Flow.Events.length (relation.mp run)

end JsProof.JSCert.Registered.AsyncRealm

import FlowHeritageStages

/-!
Executable agreement with the Test262 SuperCall stages. IsConstructor
has a value-only interface in that model. Its closure uses the world of
the argument observation. This is the same pure observation used by
the argument stage, never a second execution on the updated world.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Heritage.Sampling
variable {m : Module} {s t : World} {a : Active} {p : Action (List Val)}
  {out : Reply} {xs : List Expr} {n : Nat}

abbrev Receipt := SuperCall.Receipt World (Option Abrupt) Val

def observe : Receipt → Result Val
  | (.normal v,t) => (.ok v,t)
  | (.initializer _ err,t) | (.stopped _ err,t) => (.error err,t)

def ops (m : Module) (a : Active) (p : Action (List Val)) (s : World) (n : Nat) :
    SuperCall.Ops World (Option Abrupt) (Option Nat) (List Val) Val where
  lookup w := (.ok a.parent,w)
  arguments := sample m p n
  constructor base := !(rejected m (sample m p n s).2 a.target base)
  typeError := some .typeError
  construct w base vs nt := sample m (construct m (nt.getD 0) vs base) n w
  bindThis := bindThis a.location
  elements := elements m a.id n

def explicit (m : Module) (a : Active) (p : Action (List Val)) (s : World) (n : Nat) : Receipt :=
  SuperCall.run (ops m a p s n) (some a.target) s

def program (m : Module) (a : Active) (p : Action (List Val)) : Op Val :=
  seq (sample m p) fun vs =>
    seq (build m a.target vs a.parent) (bind m a.id a.location)

theorem explicit_stages (m : Module) (a : Active) (p : Action (List Val)) (s : World) (n : Nat) :
    observe (explicit m a p s n) = program m a p n s := by
  rw [explicit,SuperCall.run,program,seq]
  dsimp only [ops]
  cases sample m p n s with
  | mk r u =>
    cases r with
    | error err => rfl
    | ok vs =>
      dsimp only [Option.getD]
      rw [seq,build]
      cases rejected m u a.target a.parent with
      | true => rfl
      | false =>
        cases sample m (construct m a.target vs a.parent) n u with
        | mk c w =>
          cases c with
          | error err => rfl
          | ok v =>
            rw [ite_eq_right (show ¬false = true by decide)]
            dsimp only
            rw [bind]
            cases bindThis a.location w v with
            | mk b y =>
              cases b with
              | error err => rfl
              | ok result =>
                cases result
                dsimp only
                rw [init]
                cases elements m a.id n y v with
                | mk e z => cases e <;> rfl

def action (m : Module) (a : Active) (p : Action (List Val)) : Action Val :=
  Act.bind p fun vs =>
    Act.bind (construct m a.target vs a.parent) (bindReceiver a.id a.location)

theorem explicit_models (m : Module) (a : Active) (p : Action (List Val)) :
    Models m (action m a p) (fun n s => observe (explicit m a p s n)) := by
  have ok : Models m (action m a p) (program m a p) :=
    (actual m p).bind fun vs => (build_models m a.target vs a.parent).bind
      (binding_models m a.id a.location)
  exact ok.same (fun n s => explicit_stages m a p s n)

theorem call_iff (found : active s = some a) :
    Runs (system m) (callSuper m p) s out t ↔
      ∃ n, observe (explicit m a p s n) = (tag out,t) := by
  rw [callSuper,Runs.read_iff,found]
  exact (explicit_models m a p).iff

theorem superCall_iff (found : active s = some a) :
    Runs (system m) (eval m (.superCall xs)) s out t ↔
      ∃ n, observe (explicit m a (arguments m xs) s n) = (tag out,t) := by
  rw [expression_iff,call_iff found]

theorem eventually {cs : Contracts} (found : active s = some a)
    (ran : Runs (guarded m cs) (eval m (.superCall xs)) s out t) :
    ∃ n, ∀ k ≥ n, observe (explicit m a (arguments m xs) s k) = (tag out,t) := by
  rw [expression_iff,callSuper,Runs.read_iff,found] at ran
  exact (explicit_models m a (arguments m xs)).complete ran.erase

end JsProof.Flow.Heritage.Sampling

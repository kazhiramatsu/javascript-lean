import JPreservationBridgeCountdownSyntax

/-!
CompletionFlow logs each assignment before testing its result. The
declaration need not be fresh when a non-strict caller repeats the eval.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Countdown
open Concrete Total Window Control
open JsProof.Test262
open JsProof.Test262.Completions (Scalar Assertion Observation World Completion Event returned)
open JsProof.Test262.Completions.Flow (Statement evaluate Listed driver)
open JsProof.Test262.Runtime (Lexeme)
open Cases
open Switch (Exact)
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st mid post : St} {cx : Ctx} {strict : Bool} {a : Assertion}


def Program.ready (p : Program) (s : Completions.State) : Completions.State :=
  match Completions.lookup p.name s.env with
  | some _ => s
  | none =>
    {s with env := (p.name,.data .undef) :: s.env,log := s.log ++ [.reserve p.name (.data .undef)]}


def Program.first (p : Program) (s : Completions.State) :=
  (p.ready s).install p.name (.data (.num 2))

def Program.second (p : Program) (s : Completions.State) :=
  (p.first s).install p.name (.data (.num 1))

def Program.last (p : Program) (s : Completions.State) :=
  ((p.second s).emit (.test true)).install p.name (.data (.num 0))

def Program.resultState (p : Program) (s : Completions.State) := (p.last s).emit (.test false)

def Program.events (p : Program) (hit : Bool) : List Event :=
  (if hit then [] else [.reserve p.name (.data .undef)]) ++
    [.write p.name (.data (.num 2)),.write p.name (.data (.num 1)),
      .test true,.write p.name (.data (.num 0)),.test false]

theorem Program.reserve (p : Program) (s : Completions.State) :
    Completions.Flow.prepare s [p.name] = some (p.ready s) ∧
    (Completions.lookup p.name (p.ready s).env).isSome = true := by
  rw [Completions.Flow.prepare,Completions.State.reserve,ready]
  cases found : Completions.lookup p.name s.env with
  | some val => exact ⟨rfl,by rw [found]; rfl⟩
  | none =>
    refine ⟨rfl,?_⟩
    change (Completions.lookup p.name ((p.name,.data .undef) :: s.env)).isSome = true
    rw [Completions.lookup,ite_eq_left rfl]
    rfl

theorem Program.setup (p : Program) (s : Completions.State) :
    (p.ready s).write p.name (.num 2) = some (p.first s) := by
  rw [Completions.State.write,(p.reserve s).2]
  rfl


theorem Program.installed (p : Program) (s : Completions.State) :
    Completions.lookup p.name (p.resultState s).env = some (.data (.num 0)) :=
  Completions.installed _ _ _

theorem Program.unrelated (p : Program) (s : Completions.State) {name : String}
    (other : p.name ≠ name) :
    Completions.lookup name (p.resultState s).env = Completions.lookup name s.env := by
  have ready : Completions.lookup name (p.ready s).env = Completions.lookup name s.env := by
    unfold Program.ready
    split
    · rfl
    · change Completions.lookup name ((p.name,.data .undef) :: s.env) = _
      rw [Completions.lookup,ite_eq_right other]
  have first : Completions.lookup name (p.first s).env = Completions.lookup name s.env :=
    (Completions.other_name _ _ other).trans ready
  have mid : Completions.lookup name (p.second s).env = Completions.lookup name s.env :=
    (Completions.other_name _ _ other).trans first
  exact (Completions.other_name ((p.second s).emit (.test true)) _ other).trans mid

theorem subtract {s : Completions.State} {name : String} {n : Nat}
    (lookup : Completions.lookup name s.env = some (.data (.num (n+1)))) :
    (Completions.Flow.Condition.subtractOne name).run s =
      some (decide (n ≠ 0),s.install name (.data (.num n))) := by
  have before : Completions.Flow.number s name = some (n+1) := by
    rw [Completions.Flow.number,Completions.State.read,lookup]
    rfl
  have put : s.write name (.num n) = some (s.install name (.data (.num n))) := by
    rw [Completions.State.write,lookup]
    rfl
  rw [Completions.Flow.Condition.run,before]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [put]
  rfl

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Countdown

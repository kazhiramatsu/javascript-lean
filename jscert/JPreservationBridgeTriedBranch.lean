import JPreservationBridgeTriedWorld

/-!
Unlike the ES5 result, the modern try and if both use UpdateEmpty
with undefined. We calculate the result of both visits directly from
the imported Test262 interpreter, including the branch log.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Tried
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


open Posted (Jump)
open Total.Heap
variable {n : Nat}

open JsProof.Test262.Completions.Flow (Condition Mutation)

def Program.choose (p : Program) : Statement :=
  .choose (.variable p.name) (.block [p.route.modern p.again]) .blank
def Program.inner (p : Program) : Statement := .block [p.choose,.value p.prior.value]
def Program.exit (p : Program) : Completions.Completion := ⟨(jump p.again).kind,some .undef⟩

theorem condition_run {s : Completions.State} {x} {b : Bool}
    (read : Completions.lookup x s.env = some (.data (.num n)))
    (eq : Scalar.test (.num n) = b) :
    (Condition.variable x).run s = some (b,s) := by
  rw [Condition.run,Completions.State.read,read,←eq]
  rfl

theorem Program.old_body (p : Program) (s : Completions.State) :
    evaluate 8 22 p.inner ((p.zero s).emit (.test true)) =
      some (returned p.prior.value,p.skipped s) := by
  let start := (p.zero s).emit (.test true)
  have test := condition_run (s := start) (x := p.name) (n := 0) (b := false)
    (Completions.installed _ _ _) (by decide +kernel)
  have select : evaluate 8 21 p.choose start = some (returned .undef,p.skipped s) :=
    Completions.Flow.branch (yes := evaluate 8 20 (.block [p.route.modern p.again]))
      (no := evaluate 8 20 .blank) (c := Completions.empty) test rfl
  have later : evaluate 8 21 (.value p.prior.value) (p.skipped s) =
      some (returned p.prior.value,p.skipped s) := rfl
  have steps : Listed (evaluate 8 21) [p.choose,.value p.prior.value]
      start (returned p.prior.value) (p.skipped s) :=
    .step select rfl (.step later rfl .done)
  exact steps.replay

theorem route_runs (route : Route) (again : Bool) (s : Completions.State) :
    evaluate 8 20 (.block [route.modern again]) s =
      some (⟨(jump again).kind,some .undef⟩,route.enter s) := by
  cases route <;> cases again <;> rfl

theorem Program.new_body (p : Program) (s : Completions.State) :
    evaluate 8 22 p.inner ((p.one s).emit (.test true)) =
      some (p.exit,p.enter s) := by
  let start := (p.one s).emit (.test true)
  have test := condition_run (s := start) (x := p.name) (n := 1) (b := true)
    (Completions.installed _ _ _) (by decide +kernel)
  have select : evaluate 8 21 p.choose start = some (p.exit,p.enter s) :=
    Completions.Flow.branch (yes := evaluate 8 20 (.block [p.route.modern p.again]))
      (no := evaluate 8 20 .blank) test (route_runs p.route p.again _)
  have gone : p.exit.kind ≠ .normal := by
    unfold exit
    cases p.again <;> intro bad <;> cases bad
  have steps : Listed (evaluate 8 21) [p.choose,.value p.prior.value]
      start p.exit (p.enter s) := .exit select gone
  exact steps.replay

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Tried

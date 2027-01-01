import JPreservationBridgeCountdownWorld

/-!
Both rounds are derived from independent CompletionFlow tests. The
terminal false test writes zero and leaves the body's carried value.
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

theorem Program.evaluates (p : Program) (s : Completions.State) :
    evaluate 2 4 p.statement (p.first s) = some (returned p.modern,p.resultState s) := by
  let g : Completions.Flow.Loop :=
    ⟨.subtractOne p.name,evaluate 2 3 (.block p.body.items),.none,[]⟩
  apply (Completions.Flow.loop_iff (inner := evaluate 2 3)
    (setup := .none) (test := .subtractOne p.name) (advance := .none)
    (body := .block p.body.items) (rounds := 2) (s := p.first s)).mpr
  have entered : g.test.run (p.first s) = some (true,p.second s) :=
    subtract (n := 1) (s := p.first s) (name := p.name) (Completions.installed _ _ _)
  have stopped : g.test.run ((p.second s).emit (.test true)) = some (false,p.last s) :=
    subtract (n := 0) (s := (p.second s).emit (.test true)) (name := p.name)
      (Completions.installed _ _ _)
  have inner := Completions.Flow.evaluation_grows (Nat.le_refl 3)
    (by decide : 1 ≤ 2) _ _ _ _ (p.body.runs ((p.second s).emit (.test true)))
  have first := Completions.Flow.continued_test (p := g) (r := (p.second s).emit (.test true))
    entered inner p.continues.2 rfl .undef
  have endAt := Completions.Flow.false_test (p := g) stopped
  exact ⟨p.first s,2,rfl,.next first (.endAt (endAt _)),Nat.le_refl _⟩

theorem Program.run (p : Program) (s : Completions.State) :
    p.flow.run 24 8 s = some (returned p.modern,p.resultState s) := by
  have loop := Completions.Flow.evaluation_grows (by decide : 4 ≤ 23)
    (by decide : 2 ≤ 8) _ _ _ _ (p.evaluates s)
  have finish : Listed (evaluate 8 23) [p.statement] (p.first s)
      (returned p.modern) (p.resultState s) := by
    rw [← Completions.append_empty (returned p.modern)]
    exact .step loop rfl .done
  have leading := (block_list [p.prior] (p.first s)).refine
    (Completions.Flow.evaluation_grows (by decide : 1 ≤ 23) (by decide : 1 ≤ 8))
  exact Completions.Flow.script_iff.mpr ⟨p.ready s,p.first s,(p.reserve s).1,p.setup s,
    (Completions.Flow.appended leading rfl finish).replay⟩

def presentAt (strict : Bool) (w : World) (p : Program) :=
  (Completions.lookup p.name (w.enter strict false).env).isSome

theorem recorded (p : Program) (w : World) (strict : Bool) :
    (p.resultState (w.enter strict false)).log = p.events (presentAt strict w p) := by
  unfold Program.resultState Program.last Program.second Program.first Program.ready
    Program.events presentAt
  cases e : Completions.lookup p.name (w.enter strict false).env <;> rfl

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Countdown

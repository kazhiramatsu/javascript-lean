import JPreservationBridgeMutableWorld

/-!
Independently evaluate the recovered Flow script with its declaration
pass. The step proof uses one or two rounds. The larger driver budget
is obtained by fuel monotonicity, with the entire log unchanged.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Mutable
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

theorem Counter.resume (p : Counter) : p.body.mark.completion.proceed [] = true := by
  rw [Mark.completion]
  cases h : p.body.mark.mode with
  | ordinary | more => rfl
  | stop => exact False.elim (p.progress h)

theorem Counter.update_run (p : Counter) (s : Completions.State) (on : p.enter = true) :
    p.update.run ((p.first s).emit (.test true)) = some (p.last s) := by
  rw [update,last,ite_eq_left on,ite_eq_left on,Completions.Flow.Mutation.run,
    Completions.State.write]
  have bound : Completions.lookup p.name ((p.first s).emit (.test true)).env =
      some (.data (.bool p.enter)) := Completions.installed _ _ _
  rw [bound]
  rfl

theorem Counter.evaluates (p : Counter) (s : Completions.State) :
    evaluate 2 4 p.statement (p.ready s) = some (returned p.modern,p.resultState s) := by
  let g : Completions.Flow.Loop :=
    ⟨.variable p.name,evaluate 2 3 (.block p.body.items),p.update,[]⟩
  apply (Completions.Flow.loop_iff (inner := evaluate 2 3)
    (setup := .assign p.name (.bool p.enter)) (test := .variable p.name)
    (advance := p.update) (body := .block p.body.items)
    (rounds := 2) (s := p.ready s)).mpr
  have stopped : g.test.run (p.last s) = some (false,p.last s) := by
    change (Completions.Flow.Condition.variable p.name).run _ = _
    rw [Completions.Flow.Condition.run,p.last_read]
    rfl
  have endAt := Completions.Flow.false_test (p := g) stopped
  have start : (Completions.Flow.Mutation.assign p.name (.bool p.enter)).run (p.ready s) =
      some (p.first s) := p.setup s
  cases h : p.enter with
  | false =>
    rw [h] at start
    have unchanged : p.last s = p.first s := by rw [last,h]; rfl
    have none : p.modern = .undef := by rw [modern,finish,h]; rfl
    rw [none]
    refine ⟨p.last s,1,by rw [unchanged]; exact start,.endAt (endAt _),by decide⟩
  | true =>
    rw [h] at start
    have entered : g.test.run (p.first s) = some (true,p.first s) := by
      change (Completions.Flow.Condition.variable p.name).run _ = _
      rw [Completions.Flow.Condition.run,(Completions.write_read (p.setup s)).1,h]
      rfl
    have inner := Completions.Flow.evaluation_grows (Nat.le_refl 3)
      (by decide : 1 ≤ 2) _ _ _ _ (p.body.runs ((p.first s).emit (.test true)))
    have first := Completions.Flow.continued_test (p := g)
      entered inner p.resume (p.update_run s h) .undef
    have value : p.modern = Completions.Flow.carry p.body.mark.completion .undef := by
      rw [modern,finish,h]
      rfl
    rw [value]
    exact ⟨p.first s,2,start,.next first (.endAt (endAt _)),Nat.le_refl _⟩

theorem Counter.run (p : Counter) (s : Completions.State) :
    p.flow.run 24 8 s = some (returned p.modern,p.resultState s) := by
  have loop := Completions.Flow.evaluation_grows (by decide : 4 ≤ 23)
    (by decide : 2 ≤ 8) _ _ _ _ (p.evaluates s)
  have finish : Listed (evaluate 8 23) [p.statement] (p.ready s)
      (returned p.modern) (p.resultState s) := by
    rw [← Completions.append_empty (returned p.modern)]
    exact .step loop rfl .done
  have leading := (block_list [p.prior] (p.ready s)).refine
    (Completions.Flow.evaluation_grows (by decide : 1 ≤ 23) (by decide : 1 ≤ 8))
  exact Completions.Flow.script_iff.mpr ⟨p.ready s,p.ready s,(p.reserve s).1,rfl,
    (Completions.Flow.appended leading rfl finish).replay⟩

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Mutable

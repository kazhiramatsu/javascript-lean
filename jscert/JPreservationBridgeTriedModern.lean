import JPreservationBridgeTriedBranch

/-!
Derive the complete modern result, without looking at the assertion's
expected value. The two decisions inspect the numeric counter at the
same points as the ES5 loop with the same upper bound.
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

theorem tested {s : Completions.State} {x}
    (seen : Completions.lookup x s.env = some (.data (.num n))) :
    (Condition.lessThan x 2).run s = some (decide (n < 2),s) := by
  rw [Condition.run,Completions.Flow.number,Completions.State.read,seen]
  rfl

theorem advance {s : Completions.State} {x}
    (seen : Completions.lookup x s.env = some (.data (.num n))) (small : n ≤ 2000) :
    (Mutation.increment x).run s = some (s.install x (.data (.num (n+1)))) := by
  have read : Completions.Flow.number s x = some n := by
    rw [Completions.Flow.number,Completions.State.read,seen]
    rfl
  have put : s.write x (.num (n+1)) = some (s.install x (.data (.num (n+1)))) := by
    rw [Completions.State.write,seen]
    rfl
  rw [Mutation.run,read]
  simp [guard,small,put]

theorem Program.looped (p : Program) (s : Completions.State) :
    evaluate 8 23 p.statement (p.ready s) = some (returned .undef,p.last s) := by
  let g : Completions.Flow.Loop :=
    ⟨.lessThan p.name 2,evaluate 8 22 p.inner,.increment p.name,[]⟩
  apply (Completions.Flow.loop_iff (inner := evaluate 8 22)
    (setup := .assign p.name (.num 0)) (test := .lessThan p.name 2) (advance := .increment p.name)
    (body := p.inner) (rounds := 8) (s := p.ready s)).mpr
  have first := Completions.Flow.continued_test (p := g)
    (tested (s := p.zero s) (n := 0) (x := p.name) (Completions.installed _ _ _))
    (p.old_body s) rfl (advance (s := p.skipped s) (n := 0) (x := p.name)
      (Completions.installed _ _ _) (by decide)) .undef
  have second := tested (s := p.one s) (n := 1) (x := p.name) (Completions.installed _ _ _)
  unfold last
  cases eq : p.again with
  | false =>
    have endAt := Completions.Flow.abrupt_test (p := g) second (p.new_body s)
      (by rw [exit,eq]; rfl) p.prior.value
    rw [exit,eq] at endAt
    exact ⟨p.zero s,2,p.setup s,.next first (.endAt endAt),by decide⟩
  | true =>
    have more := Completions.Flow.continued_test (p := g) second (p.new_body s)
      (by rw [exit,eq]; rfl) (advance (p.one_live s) (by decide)) p.prior.value
    have last := Completions.Flow.false_test (p := g)
      (tested (s := p.two s) (n := 2) (x := p.name) (Completions.installed _ _ _)) .undef
    exact ⟨p.zero s,3,p.setup s,.next first (.next more (.endAt last)),by decide⟩

theorem Program.modern (p : Program) (s : Completions.State) :
    p.flow.run 24 8 s = some (returned .undef,p.last s) := by
  have finish : Listed (evaluate 8 23) [p.statement] (p.ready s)
      (returned .undef) (p.last s) := by
    rw [← Completions.append_empty (returned .undef)]
    exact .step (p.looped s) rfl .done
  exact Completions.Flow.script_iff.mpr ⟨p.ready s,p.ready s,(p.reserve s).1,rfl,finish.replay⟩

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Tried

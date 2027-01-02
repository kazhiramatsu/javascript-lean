import FlowJumpGroupNumeric
import FlowJumpGroupKeys
import FlowJumpGroupValues
import FlowSeries

/-!
A reset preserves every cell except count. Only normal completion
admits the two assertions. The next command starts in the very same
state in which the preceding assertions succeeded.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.JumpGroupComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open TryFlowComposition (Block Implements follow)
open TryLoopComposition (Actions Models Execution pump pump_eq)
open Values (Number Text)
open JumpGroup (Atom Act Inner Numeric Job Form Command successor)
variable {x y : Work} {a b : Act} {ls : List String} {s t : World}
  {r : TryFlow.Result Atom} {n fuel : Nat} {target : String} {msg : Text}
  {c : Command} {p q : JumpGroup.Program}

def action (ls : List String) : Job → Work
  | .numeric op n => numeric op n ls
  | .keys name message => wrap ls (keyLoop name message) []
  | .values name message => wrap ls (valueLoop name message) []

theorem action_eq (ls job) : Implements (action ls job) (JumpGroup.action ls job) := by
  cases job with
  | numeric op n => exact numeric_eq op n ls
  | keys name message => exact wrap_eq (keys_eq name message) ls []
  | values name message => exact wrap_eq (values_eq name message) ls []

theorem action_iff {job} : Trace (action ls job) s r t ↔ JumpGroup.Executed ls job s (r,t) := by
  rw [Trace,trace_iff,action_eq,JumpGroup.execution_iff]

def report (c : Command) : Code World Unit :=
  .read fun u =>
    insist (c.onCount.test u.count) (insist (JumpGroup.also c.onIndex u) (.done ()))

theorem report_iff : Trace (report c) s () t ↔
    c.onCount.Holds s.count ∧ JumpGroup.Also c.onIndex s ∧ s = t := by
  rw [Trace,trace_iff,report,effect,← JumpGroup.Assertion.valid,← JumpGroup.also_iff]
  cases c.onCount.test s.count <;> cases JumpGroup.also c.onIndex s <;>
    simp only [insist,effect,Option.some.injEq,Prod.mk.injEq,Bool.false_eq_true,
      ite_false,ite_true,reduceCtorEq,false_and,true_and]

def command (c : Command) : Code World Unit :=
  .read fun s => .write {s with count := 0}
    ((action c.labels c.job).bind fun
      | .normal _ => report c
      | _ => .blocked "an abrupt exit prevents the assertions")

theorem command_iff : Trace (command c) s () t ↔
    ∃ slot, JumpGroup.Executed c.labels c.job {s with count := 0} (.normal slot,t) ∧
      c.onCount.Holds t.count ∧ JumpGroup.Also c.onIndex t := by
  rw [Trace,trace_iff,command,effect,effect,← trace_iff,← Trace,bind_iff]
  constructor
  · rintro ⟨exit,u,path,reached⟩
    cases exit <;> try (rw [Trace,trace_iff] at reached;cases reached)
    next slot =>
      obtain ⟨count,idx,rfl⟩ := report_iff.mp reached
      exact ⟨slot,action_iff.mp path,count,idx⟩
  · rintro ⟨slot,path,count,idx⟩
    exact ⟨.normal slot,t,action_iff.mpr path,report_iff.mpr ⟨count,idx,rfl⟩⟩

def run := Flow.Series.compile command

theorem append : Trace (run (p ++ q)) s () t ↔
    ∃ u, Trace (run p) s () u ∧ Trace (run q) u () t :=
  Flow.Series.trace_append

theorem reports_iff : (∃ t, Trace (run p) s () t) ↔ JumpGroup.Reports p s := by
  induction p generalizing s with
  | nil => exact ⟨fun _ => .done,fun _ => ⟨s,done_iff.mpr ⟨rfl,rfl⟩⟩⟩
  | cons x xs ih =>
    change (∃ t,Trace ((command x).bind fun _ => run xs) s () t) ↔ _
    constructor
    · rintro ⟨t,path⟩
      obtain ⟨u,first,rest⟩ := then_iff.mp path
      obtain ⟨_,executed,count,index⟩ := command_iff.mp first
      exact .step executed count index (ih.mp ⟨t,rest⟩)
    · intro ok
      cases ok with
      | step executed count index rest =>
        obtain ⟨t,path⟩ := ih.mpr rest
        exact ⟨t,then_iff.mpr ⟨_,command_iff.mpr ⟨_,executed,count,index⟩,path⟩⟩

end JsProof.Test262.JumpGroupComposition

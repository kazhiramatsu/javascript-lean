import Test262AsyncGeneratorGetterProgram

/-!
Characterization independent of the Boolean evaluator. The source's literal test of the Error message is mandatory in all successful executions. A rejected request reports the getter's error, while an injected throw at yield can be recovered and produce a distinct successful result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorGetter
open PromiseMethod (Job)
open Values

def Position.ExpectedResult : Position → Prop
  | .unopened => True
  | .completed first => first = firstExpected
  | .yielding _ v last => last = ⟨v,true⟩

theorem sameText (a b : Text) :
    (Test.mk (.text a) (.text b)).ok = true ↔ a = b := by
  rw [Test.ok_iff]
  exact ⟨fun h => by cases h; rfl,fun h => by cases h; rfl⟩

theorem result_ok (v : Datum) (x : Expected) :
    passes ((Output.mk 6 v true).tests x) = true ↔ x = ⟨v,true⟩ := by
  obtain ⟨w,d⟩ := x
  change passes [⟨v,w⟩,⟨.flag true,.flag d⟩] = true ↔ _
  rw [passes,passes,passes,Bool.and_eq_true,Bool.and_eq_true,Test.ok_iff,Test.ok_iff]
  constructor
  · rintro ⟨eq,h,_⟩
    change v = w at eq
    cases eq; cases h; rfl
  · intro h; cases h; exact ⟨rfl,rfl,rfl⟩

theorem Program.iff (p : Program) : p.Passes ↔
    p.source.message = p.message ∧ p.position.ExpectedResult := by
  rw [← p.check_iff,check,Bool.and_eq_true]
  obtain ⟨src,position,msg⟩ := p
  let test := Test.mk (.text src.message) (.text msg)
  cases position with
  | unopened =>
    change true = true ∧ passes [test] = true ↔ src.message = msg ∧ True
    rw [passes,passes,Bool.and_true,sameText]
    exact ⟨fun h => ⟨h.2,trivial⟩,fun h => ⟨rfl,h.1⟩⟩
  | completed x =>
    change passes (firstOutput.tests x) = true ∧
      passes [⟨.flag true,.flag true⟩,test] = true ↔ src.message = msg ∧ x = firstExpected
    rw [initial_ok,passes,passes,passes,Bool.and_true]
    change x = firstExpected ∧ (true && test.ok) = true ↔ _
    rw [Bool.true_and,sameText]
    exact ⟨fun h => ⟨h.2,h.1⟩,fun h => ⟨h.2,h.1⟩⟩
  | yielding _ v last =>
    change true = true ∧ passes (test :: (Output.mk 6 v true).tests last) = true ↔
      src.message = msg ∧ last = ⟨v,true⟩
    rw [passes,Bool.and_eq_true,sameText,result_ok]
    exact ⟨fun h => h.2,fun h => ⟨rfl,h⟩⟩

structure Evidence (p : Program) (js : List Job) (t : State) : Prop where
  execution : p.Execution js t
  order : js = p.route.jobs
  cost : ∀ n, p.run n = some t ↔ p.cost ≤ n
  result : Delivery p.route true t
  assertions : t.client.observed = p.route.way.prior ++ p.route.tests
  original : t.world.tasks.lookup p.position.broken =
    some (.settled (.fulfilled (.scalar p.source.original)))
  getter : t.client.heap.extra = [⟨3,.object 0,[]⟩]
  caughtObject : t.client.heap.node 5 = some (exception p.source.message)
  once : ∀ token, PromiseMethod.wins token t.world.trace ≤ 1
  message : p.source.message = p.message
  expected : p.position.ExpectedResult

theorem Program.evidence {p : Program} (ok : p.Passes) : ∃ js t, Evidence p js t := by
  have expected := p.iff.mp ok
  have checked := p.check_iff.mpr ok
  rw [check,Bool.and_eq_true] at checked
  obtain ⟨t,run,delivery⟩ := p.total
  rw [Post,ite_eq_left checked.1,checked.2] at delivery
  have exactReads := delivery.read_all checked.2
  refine ⟨p.jobs,t,run,?_,?_,delivery,exactReads.1,run.preserves,exactReads.2.1,
    exactReads.2.2,run.once,expected.1,expected.2⟩
  · rw [jobs,ite_eq_left checked.1]
  · intro n
    rw [← p.count]
    exact run.threshold n

end JsProof.Test262.AsyncGeneratorGetter

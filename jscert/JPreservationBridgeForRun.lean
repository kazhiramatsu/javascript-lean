import JPreservationBridgeForFrame

/-!
The finite execution relation consumes a targeted break before
returning to the outer statement list. Compare its optional result
with the ECMAScript 2025 loop accumulator, initialized to undefined.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Counted
open Concrete Total Window Control
open JsProof.Test262
open JsProof.Test262.Completions (Scalar)
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

open JsProof.Test262.Completions.Flow (Statement)
open JsProof.Test262.Runtime (Lexeme)
open Total.Heap
open JsProof.Test262.Completions.Flow (evaluate Listed)
open JsProof.Test262.Completions (Assertion Observation World)

open JsProof.Test262.Completions (Completion Exit Event returned)
open JsProof.Test262.Completions.Flow (driver)
open Series (Plan)
variable {cfg : Input} {st : St} {cx : Ctx}
open Posted (Jump)
open Statements (Component Grammar Law Linked)
open Switch (Exact)
open JsProof.Test262.Completions.Flow (evaluation_grows)
open Cases

theorem PlanFor.body_clean (p : PlanFor) (h : Start cfg st cx) :
    (F.stat_block_1 (p.body.body h)).val.ok = true := by
  have src := (p.body.block h).syntaxOK
  rw [Sequence.block_code (code := p.body.body h) rfl src]
  exact (Sequence.block_source src).clean

theorem PlanFor.step (p : PlanFor) (h : Start cfg st cx) (taken : p.guard.value.test = true) :
    Exact cfg st cx (F.stat_for_4_5 plain F.resvalue_empty_0 (F.Some_1 p.test) F.None_0
      (F.stat_block_1 (p.body.body h))) (p.finish.out st h.state) := by
  have nil : F.resvalue_empty_0.val.ok = true := by
    rw [Switch.empty_val]
    exact (blank.regular h.state rfl).value.clean h.state
  have key := ForLoop.some_clean p.test_source.clean
  have clean := p.body_clean h
  have hp := p.body.mark.report h.state
  have changed : (p.finish.hold st h.state).val =
      Loop.update F.resvalue_empty_0.val p.body.mark.result := by
    rw [Switch.empty_val]
    change slot p.finish.value = _
    rw [finish,ite_eq_left taken]
    exact (Posted.remember p.body.mark.mode.exit p.body.mark.value).symm
  apply ForLoop.body plain_clean nil key ForLoop.no_init_clean clean (p.body.exact h)
  apply ForLoop.pending plain_clean nil key ForLoop.no_init_clean clean hp changed
  apply ForLoop.consume plain_clean key ForLoop.no_init_clean clean
    (hp.result.clean hp.state) (p.finish.regular h.state p.normal)
  apply (Loop.stop_iff (x := hp.record) (labs := plain) h.state hp.result plain_clean).mpr
  change Loop.stop Loop.plain p.body.mark.result = true
  rw [Mark.result,Mark.completion,p.exits taken]
  rfl

theorem PlanFor.exact (p : PlanFor) (h : Start cfg st cx) :
    Exact cfg st cx (p.command h plain) (p.finish.out st h.state) := by
  have nil : F.resvalue_empty_0.val.ok = true := by
    rw [Switch.empty_val]
    exact (blank.regular h.state rfl).value.clean h.state
  have clean := p.body_clean h
  apply ForLoop.begin_empty plain_clean (ForLoop.some_clean p.test_source.clean)
    ForLoop.no_init_clean clean
  have test := p.checked h
  cases eq : p.guard.value.test with
  | false =>
    rw [eq] at test
    have off : p.finish = blank := by rw [finish,eq]; rfl
    have reg := p.finish.regular h.state p.normal
    have same : p.finish.hold st h.state = F.resvalue_empty_0 := by
      rw [off]
      exact Subtype.ext Switch.empty_val.symm
    rw [same] at reg
    exact ForLoop.tested plain_clean nil ForLoop.no_init_clean clean test
      (ForLoop.idle plain_clean p.test_source.clean ForLoop.no_init_clean clean reg)
  | true =>
    rw [eq] at test
    exact ForLoop.tested plain_clean nil ForLoop.no_init_clean clean test
      (ForLoop.active plain_clean nil p.test_source.clean ForLoop.no_init_clean clean
        h.state (p.step h eq))

theorem PlanFor.legacy (p : PlanFor) (h : Start cfg st cx) :
    Effect cfg st.val cx.val p.component.code st.val (result "normal" (slot p.component.old)) := by
  obtain ⟨src,raw⟩ := p.statement h (l := plain) Loop.plain_source
  have effect := Switch.effect (cmd := p.command h plain)
    (raw.symm ▸ src) h.context (p.exact h) (p.finish.regular h.state p.normal)
  rw [raw] at effect
  exact effect

theorem PlanFor.run (p : PlanFor) (s : Completions.State) :
    evaluate 1 4 p.component.statement s =
      some (returned p.component.modern,Posted.logging s p.component.log) := by
  let g : Completions.Flow.Loop :=
    ⟨.literal p.guard.value,evaluate 1 3 (.block p.body.items),.none,[]⟩
  apply (Completions.Flow.loop_iff (inner := evaluate 1 3) (setup := .none)
    (test := .literal p.guard.value) (advance := .none) (body := .block p.body.items)
    (rounds := 1) (s := s)).mpr
  have tested : g.test.run s = some (p.guard.value.test,s) := rfl
  cases eq : p.guard.value.test with
  | false =>
    rw [eq] at tested
    have ending := Completions.Flow.false_test (p := g) tested .undef
    have off : p.finish = blank := by rw [finish,eq]; rfl
    simp only [component,off,eq]
    exact ⟨s,1,rfl,.endAt ending,Nat.le_refl _⟩
  | true =>
    rw [eq] at tested
    have ending := Completions.Flow.abrupt_test (p := g) tested
      (p.body.runs (s.emit (.test true))) (by rw [Mark.completion,p.exits eq]; rfl) .undef
    rw [Mark.completion,p.exits eq] at ending
    change g.round _ _ = some (.leave (Completions.Flow.stop
      ⟨.stop none,p.body.mark.value⟩ _) _) at ending
    rw [Completions.Flow.stop_unlabeled] at ending
    simp only [component,finish,eq,ite_true]
    exact ⟨s,1,rfl,.endAt ending,Nat.le_refl _⟩

theorem PlanFor.law (p : PlanFor) (bridge : Projects (Execution.Derives cfg)) :
    Law cfg p.component :=
  ⟨(p.raw bridge).1,(p.raw bridge).2,p.info,fun hs hc => p.legacy ⟨bridge,hs,hc⟩,
    fun s => evaluation_grows (by decide : 4 ≤ 23) (by decide : 1 ≤ 8) _ _ _ _ (p.run s)⟩

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Counted

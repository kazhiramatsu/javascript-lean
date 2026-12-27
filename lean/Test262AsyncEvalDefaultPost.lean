import Test262AsyncEvalDefaultQueue

/-!
Full observer criteria. A successful syntax exception requires an actual legal declaration with a conflicting name, no effect on the body counter, the requested error constructor, and the matching client completion mode.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncEvalDefault
def check (promise : Bool) (p : Program) : Bool :=
  decide (p.fn.promise = promise) && valid p.fn &&
    match inner p.fn.text with
    | none => false
    | some d =>
      let c := client p d
      (driver c).check (jobs c.promise)

structure Verified (promise : Bool) (p : Program) : Prop where
  mode : p.fn.promise = promise
  legal : valid p.fn = true
  execution : ∃ d, inner p.fn.text = some d ∧ (driver (client p d)).Passes

theorem check_iff {promise : Bool} {p : Program} :
    check promise p = true ↔ Verified promise p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_iff]
  constructor
  · rintro ⟨⟨mode,legal⟩,ok⟩
    refine ⟨mode,legal,?_⟩
    cases hin : inner p.fn.text with
    | none => rw [hin] at ok; cases ok
    | some d =>
      rw [hin] at ok
      exact ⟨d,rfl,(checked_iff _).mp ok⟩
  · rintro ⟨mode,legal,d,hin,ok⟩
    refine ⟨⟨mode,legal⟩,?_⟩
    rw [hin]
    exact (checked_iff _).mpr ok

theorem never_parser_failure {promise : Bool} {p : Program} (h : inner p.fn.text = none) :
    check promise p = false := by
  rw [check,h]
  exact Bool.and_false _

theorem conditions {promise : Bool} {p : Program} {d : Declaration}
    (decoded : inner p.fn.text = some d) :
    check promise p = true ↔ p.fn.promise = promise ∧ valid p.fn = true ∧
      d.name ∈ p.fn.names ∧ p.expected = .syntax ∧ p.count = 0 := by
  have equivalent := (passes_iff (client p d)).trans (correct_iff p d (parsed decoded).distinct.2)
  rw [check_iff]
  constructor
  · rintro ⟨mode,legal,d',found,passes⟩
    rw [decoded] at found
    cases found
    exact ⟨mode,legal,equivalent.mp passes⟩
  · rintro ⟨mode,legal,ok⟩
    exact ⟨mode,legal,d,decoded,equivalent.mpr ok⟩

theorem Verified.unique {promise : Bool} {p : Program} (h : Verified promise p) :
    p.fn.names.Nodup := by
  have legal := h.legal
  rw [valid,Bool.and_eq_true,Bool.and_eq_true] at legal
  exact Defaults.Read.unique_iff.mp legal.1.2

theorem Verified.default_uninitialized {promise : Bool} {p : Program} (h : Verified promise p) :
    AsyncEvalParams.lookup p.fn.current p.fn.frame = some .uninitialized := by
  have legal := h.legal
  rw [valid,Bool.and_eq_true,Bool.and_eq_true] at legal
  have ok := (Values.checked_all _ _).mp legal.1.1 p.fn.current (List.mem_append_right _ (.head _))
  rw [admissible,Bool.and_eq_true] at ok
  exact reserved_before_eval h.unique (.head _) (of_decide_eq_true ok.2).2

theorem Verified.blocked {promise : Bool} {p : Program} (h : Verified promise p) :
    ∃ d, inner p.fn.text = some d ∧ Parsed p.fn.text d ∧
      d.name ∈ p.fn.names ∧ ScopeEval.Clash d.name p.fn.interval ∧
      ScopeEval.Instantiated false p.fn.interval d.name .syntaxError ∧
      (∀ old rhs, invoke p.fn old ⟨d.name,rhs⟩ = early p.fn old) ∧
      p.expected = .syntax ∧ p.count = 0 := by
  obtain ⟨d,parse,_⟩ := h.execution
  obtain ⟨_,_,bound,last⟩ := (conditions parse).mp (check_iff.mpr h)
  have ok := (parsed parse).distinct.2
  have hit := (clash_iff p.fn ok).mpr bound
  exact ⟨d,parse,parsed parse,bound,hit,.syntaxError hit,
    fun old rhs => skip_initializer p.fn old _ ok bound rhs,last⟩

theorem observer {c s t js} (h : AsyncEdge.Execution (driver c) s js t) :
    js.map Prod.fst = (success c.promise).path ∧ t.data = success c.promise ∧
    t.tasks.queue = [] ∧ t.tasks.unhandled = [] ∧
    ∀ n, (driver c).run n = some t ↔ jobs c.promise ≤ n := by
  have trace := h.post (fun _ => True) State.path Prod.fst
    (by
      intro data ops start
      change launch c = some (data,ops) at start
      unfold launch at start
      split at start <;> cases start <;> exact ⟨trivial,rfl⟩)
    (by
      intro fresh fromState j last ops step _
      change handle c fresh fromState j = some (last,ops) at step
      unfold handle at step
      obtain ⟨⟨y,z⟩,_,eq⟩ := AsyncEdge.bind_some step
      cases eq
      exact ⟨trivial,rfl⟩)
  have data : t.data = success c.promise := of_decide_eq_true h.accepted.1
  rw [data] at trace
  refine ⟨trace.2.symm,data,h.steps.empty,h.accepted.2,?_⟩
  have len := congrArg List.length trace.2
  have size : (success c.promise).path.length = jobs c.promise := by cases c.promise <;> rfl
  rw [size,List.length_map] at len
  intro n
  rw [h.replay,len]

end JsProof.Test262.AsyncEvalDefault

import Test262AsyncInterleavedChecks

/-!
The exact job count also holds in the uninstrumented machine. The
visible trace is a consequence of the FIFO projection and successful
execution. The expected array need not be supplied by any external
derivation or trace generator.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Interleaved
variable {p : Program} {s t : World} {js : List Job}

theorem check_iff (p) : check p = true ↔ ∃ s js t, Execution p s js t := by
  constructor
  · intro yes
    rw [check] at yes
    cases found : evaluate p with
    | none => rw [found] at yes; cases yes
    | some answer =>
      obtain ⟨s,js,t⟩ := answer
      rw [found] at yes
      rw [evaluate] at found
      obtain ⟨first,start,found⟩ := AsyncEdge.bind_some found
      obtain ⟨⟨jobs,last⟩,run,h⟩ := AsyncEdge.bind_some found
      cases h
      exact ⟨_,_,_,start,(receipt_iff.mp run).1,yes⟩
  · rintro ⟨s,js,t,run⟩
    have count := (details run).2.2.1
    have replay := receipt_replay run.2.1 (Nat.le_of_eq count)
    rw [check,evaluate,run.1]
    change (match receipt (instrumented p) (budget p.flavor) s >>= _ with
      | some (a,b,c) => accept p a b c
      | none => false) = true
    rw [replay]
    exact run.2.2

theorem Execution.observations (run : Execution p s js t) :
    t.data.status = .done ∧ t.data.actual = p.expected ∧
      t.data.checked = [p.expected] ∧ t.data.reports = [[.scalar .undef]] ∧
      t.tasks.unhandled = [] ∧ t.tasks.queue = [] ∧
      ∀ i, i < t.tasks.fresh → ∃ q, t.tasks.lookup i = some (.settled q) := by
  have hs := (details run).2.2.2
  rw [finalOK,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    Bool.and_eq_true,Bool.and_eq_true] at hs
  exact ⟨of_decide_eq_true hs.1.1.1.1.1,of_decide_eq_true hs.1.1.1.1.2,
    of_decide_eq_true hs.1.1.1.2,of_decide_eq_true hs.1.1.2,of_decide_eq_true hs.1.2,
    run.2.1.empty,(settled_iff ..).mp hs.2⟩

theorem Execution.walk {n} (run : Execution p s js t) (kind : p.flavor = .walk n) :
    visible js = schedule n ∧
    p.expected = promised (n*2) :: traces (schedule n) ∧
    (visible js).length = 2+n*4 := by
  have start := (details run).1
  rw [kind,initialOK,Bool.and_eq_true] at start
  obtain ⟨queue,log⟩ := order kind (of_decide_eq_true start.2)
    (of_decide_eq_true start.1) run.2.1
  exact ⟨queue,run.observations.2.1.symm.trans log,(congrArg List.length queue).trans (length _)⟩

theorem Execution.budget_exact (run : Execution p s js t) (fuel : Nat) :
    (∃ last, (concrete p).run s fuel = some last) ↔ budget p.flavor ≤ fuel := by
  rw [← (details run).2.2.1]
  exact (erase run.2.1).budget fuel

theorem Execution.frame (run : Execution p s js t) :
    ∃ added, js = s.tasks.queue ++ added ∧ Async.Change s.tasks t.tasks added :=
  retained (erase run.2.1)

end JsProof.Test262.Interleaved

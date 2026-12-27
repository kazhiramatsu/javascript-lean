import Test262DynamicOptionQueue

/-!
A passing trace has exactly one observed check per input, all checks before the aggregate callbacks and one successful terminal report. The concrete run bound is exact. The proof does not count the existence of an initial command list or an empty queue alone as evidence of success.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicOption.Fault
open AsyncGeneratorBrand (Job Site)
open AsyncEdge (Execution)

structure Completed (p : Program) (s : World) (js : List Job) (t : World) : Prop where
  run : Execution p.driver s js t
  inputs : ∃ answers, Issued p.calls answers
  order : js = p.jobs
  values : t.data.data.values = p.entries
  reports : t.data.data.reports = [Async.undef]
  remaining : t.data.data.remaining = 0
  idle : t.tasks.queue = []
  clean : t.tasks.unhandled = []

theorem completed {p : Program} {s js t} (h : Execution p.driver s js t) : Completed p s js t := by
  obtain ⟨ops,start⟩ := (AsyncEdge.sent h.start).1
  obtain ⟨_,results,issued,_⟩ := Program.origin start
  have accept : p.accept t.data = true := h.accepted.1
  rw [Program.accept,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at accept
  exact ⟨h,⟨results,issued⟩,(history h).symm.trans (of_decide_eq_true accept.1.1.1),
    of_decide_eq_true accept.2,of_decide_eq_true accept.1.1.2,of_decide_eq_true accept.1.2,
    h.steps.empty,h.accepted.2⟩

def Program.check (p : Program) := p.driver.check p.jobs.length

theorem Program.check_iff (p : Program) :
    p.check = true ↔ ∃ s js t, Completed p s js t := by
  constructor
  · intro ok
    obtain ⟨s,js,t,run⟩ := p.driver.checked ok
    exact ⟨s,js,t,completed run⟩
  · rintro ⟨s,js,t,c⟩
    have replay := (c.run.replay p.jobs.length).mpr (by rw [c.order]; exact Nat.le_refl _)
    rw [Program.check,AsyncEdge.Driver.check,replay,Option.any_some]
    exact decide_eq_true c.run.accepted

theorem Completed.minimum {p : Program} {s js t} (h : Completed p s js t) (fuel : Nat) :
    p.driver.run fuel = some t ↔ p.jobs.length ≤ fuel := by
  rw [h.run.replay,h.order]

theorem Issued.at_input {cs answers left c right} (h : Issued cs answers)
    (atInput : cs = left ++ c :: right) : ∃ response, Issues c response := by
  induction left generalizing cs answers with
  | nil =>
    cases h with
    | stop => cases atInput
    | step one _ => cases atInput; exact ⟨_,one⟩
  | cons x xs ih =>
    cases h with
    | stop => cases atInput
    | step _ rest => exact ih rest (List.cons.inj atInput).2

theorem inspection_at (mode : Probe) (i : Nat) (left : List Call) (c : Call) (right : List Call) :
    (Site.inspect (i+left.length) .type,mode.expected (i+left.length)) ∈
      inspections mode i (left ++ c :: right) := by
  induction left generalizing i with
  | nil => exact .head _
  | cons x xs ih =>
    have tail := ih (i+1)
    rw [Nat.succ_add] at tail
    exact .tail _ tail

theorem Completed.at_input {p : Program} {s js t left c right} (h : Completed p s js t)
    (pos : p.calls = left ++ c :: right) :
    (∃ response, Issues c response) ∧
      (Site.inspect left.length .type,p.probe.expected left.length) ∈ js := by
  obtain ⟨_,issued⟩ := h.inputs
  refine ⟨issued.at_input pos,?_⟩
  have seen := inspection_at p.probe 0 left c right
  rw [Nat.zero_add] at seen
  rw [h.order,Program.jobs]
  cases shape : p.probe <;> rw [shape] at seen <;>
    rw [← pos] at seen <;> exact List.mem_append_left _ seen

end JsProof.Test262.DynamicOption.Fault

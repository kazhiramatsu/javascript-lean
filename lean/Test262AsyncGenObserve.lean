import Test262AsyncGenPost

/-! Recover the count and exception at the actual observer boundary.
    The accepted host cannot retroactively repair a failed check. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncGen
open AsyncPost Reactions
variable {p : Program} {s t : World} {id : Nat} {n : Nat}
  {expected : Fault} {reason : Async.Value} {log : List (Async.Job Tag)}

theorem clear_before {s t : Async.Runtime} (frame : Async.Effects s t)
    (clear : t.checks = true) : s.checks = true := by
  cases ok : s.checks with
  | true => rfl
  | false => have h := frame.no_erasure ok; rw [clear] at h; cases h

theorem observed_true {ok : Bool} (h : observeCheck s id ok = some t)
    (clear : t.host.checks = true) : ok = true := by
  cases ok with
  | true => rfl
  | false =>
    unfold observeCheck at h
    have failed := Segment.reject (s := s.check false) (id := id) (e := .testError) h
    have good : (s.host.checks && false) = true := clear_before failed.effects.host clear
    rw [Bool.and_false] at good
    cases good

theorem count_observed {v : Async.Value}
    (h : observe s id (.count n) (.fulfilled v) = some t)
    (clear : t.host.checks = true) : s.count = n := by
  rw [observe] at h
  exact Nat.eq_of_beq_eq_true (observed_true h clear)

theorem rejection_observed {msg : Values.Text}
    (h : observe s id (.rejectsAfter n expected msg) (.rejected reason) = some t)
    (clear : t.host.checks = true) :
    s.count = n ∧ s.fault reason = some expected := by
  rw [observe] at h
  cases compare : s.count == n with
  | true =>
    have eq := Nat.eq_of_beq_eq_true compare
    have ne : (s.count != n) = false := by
      change (!(s.count == n)) = false
      rw [compare]; rfl
    rw [ne] at h
    obtain ⟨actual,read,h⟩ := Async.bind_some h
    have witness := observed_true h clear
    have same : expected = actual := by
      cases expected <;> cases actual <;> first | rfl | cases witness
    exact ⟨eq,by rw [same]; exact read⟩
  | false =>
    have ne : (s.count != n) = true := by
      change (!(s.count == n)) = true
      rw [compare]; rfl
    rw [ne] at h
    have failed := Segment.reject (s := s.check false) (id := id) (e := .testError) h
    have good : (s.host.checks && false) = true := clear_before failed.effects.host clear
    rw [Bool.and_false] at good
    cases good

theorem inspect_count {v : Async.Value} (observer : p.observer = .count n)
    (run : Runs (loopJobs p) s ((.inspect id,.fulfilled v) :: log) t)
    (ok : Accepted t) : s.count = n := by
  cases run with
  | next _ job rest =>
    change handle p ((loopJobs p).pop s) (.inspect id,.fulfilled v) = _ at job
    rw [handle,observer] at job
    have clear := clear_before (job_effects rest).host ok.reported.2.1
    have result := count_observed job clear
    exact result

theorem inspect_rejection {msg : Values.Text} (observer : p.observer = .rejectsAfter n expected msg)
    (run : Runs (loopJobs p) s ((.inspect id,.rejected reason) :: log) t)
    (ok : Accepted t) : s.count = n ∧ s.fault reason = some expected := by
  cases run with
  | next _ job rest =>
    change handle p ((loopJobs p).pop s) (.inspect id,.rejected reason) = _ at job
    rw [handle,observer] at job
    have clear := clear_before (job_effects rest).host ok.reported.2.1
    have result := rejection_observed job clear
    exact result

end JsProof.Test262.AsyncGen

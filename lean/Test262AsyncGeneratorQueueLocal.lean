import Test262AsyncGeneratorQueueEngine

/-!
Each job decreases an upper bound on outstanding work. Its accounting identity also tracks the exact numbers of delivered method results, await resumptions and terminal callbacks still pending. The transcript keeps the observed prefix and the outcomes expected from remaining source links.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorQueue
structure Started (s : Trace) (links : List Link) (t : Actor) : Prop where
  bound : t.credit ≤ s.pending + 4 * links.length
  balance : t.score + s.pending = 2 * s.seen.length + s.waits + t.log.pending
  checks : t.log.checks = s.checks
  requests : t.transcript = s.seen ++ expected links

structure Move (s t : Actor) : Prop where
  decreases : t.credit < s.credit
  balance : s.score + 1 + t.log.pending = t.score + s.log.pending
  observable : t.log.checks = true → s.log.checks = true ∧ t.transcript = s.transcript

theorem started (id : Nat) (cursor : Cursor) (s : Trace) (links : List Link) :
    Started s links (submit id cursor s links).1 := by
  cases links with
  | nil => exact ⟨Nat.le_refl _,rfl,rfl,rfl⟩
  | cons l rest =>
    let action := (beginRequest id cursor l.request).command
    refine ⟨?_,?_,rfl,rfl⟩
    · change s.pending + 1 + (action.rank + 1 + 4 * rest.length) ≤
        s.pending + 4 * (rest.length + 1)
      refine Nat.le_trans (Nat.add_le_add_left
        (Nat.add_le_add_right (Nat.succ_le_succ action.bound) _) _) ?_
      rw [Nat.mul_succ,Nat.add_comm (4*rest.length),← Nat.add_assoc,← Nat.add_assoc]
      exact Nat.le_refl _
    · change 2 * s.seen.length + 1 + s.waits + s.pending =
        2 * s.seen.length + s.waits + (s.pending + 1)
      rw [Nat.add_right_comm _ 1 s.waits,Nat.add_right_comm _ 1 s.pending,Nat.add_assoc]

theorem delivered (fresh id : Nat) (s : Trace) (l : Link) (rest : List Link)
    (source : Operand) (k : Continuation) (r : Async.Outcome) :
    Move ⟨.active id l rest (.pause source k),s⟩ (deliver fresh id s l rest k r).1 := by
  refine ⟨?_,rfl,fun good => ⟨good,rfl⟩⟩
  exact Nat.add_lt_add_left (Nat.add_lt_add_right
    (Nat.add_lt_add_right (resume_decreases id k r) 1) _) s.pending

theorem client_score (s : Trace) (r : Response) :
    2 * s.seen.length + 1 + s.waits + 1 =
      2 * (s.observe r).seen.length + (s.observe r).waits := by
  change _ = 2 * (s.seen ++ [r]).length + s.waits
  rw [List.length_append,show [r].length = 1 from rfl,Nat.mul_succ,Nat.add_right_comm _ s.waits 1]

theorem continued (id fresh : Nat) (s : Trace) (l : Link) (rest : List Link)
    (cursor : Cursor) (r : Response) (ok : l.expected.agrees r = true) :
    Move ⟨.active id l rest (.answer cursor r),s⟩
      (submit fresh cursor (s.observe r) rest).1 := by
  have h := started fresh cursor (s.observe r) rest
  refine ⟨Nat.lt_of_le_of_lt h.bound ?_,?_,?_⟩
  · exact Nat.add_lt_add_left (Nat.lt_add_of_pos_left (Nat.zero_lt_succ 0)) s.pending
  · refine Eq.trans ?_ h.balance.symm
    exact congrArg (fun n => n + _) (client_score s r)
  · intro good
    refine ⟨h.checks.symm.trans good,h.requests.trans ?_⟩
    change (s.seen ++ [r]) ++ expected rest = s.seen ++ (l.expected.response :: expected rest)
    rw [List.append_assoc,(Expectation.agrees_iff _ _).mp ok]
    rfl

end JsProof.Test262.AsyncGeneratorQueue

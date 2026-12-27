import Test262AsyncGeneratorQueueLocal

/-!
The move laws also cover assertion failures, unexpected fulfillment, rejected client callbacks and early termination. No assumption about the final observation is needed for either bound.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorQueue
theorem failure_accounted (id : Nat) (s : Trace) (l : Link) (rest : List Link)
    (cursor : Cursor) (r : Response) :
    Move ⟨.active id l rest (.answer cursor r),s⟩
      ⟨.idle cursor,{(failed id (s.observe r) l.expected r).1 with checks := false}⟩ := by
  have lower : s.pending + 0 < s.pending + (0 + 1 + 4 * rest.length) :=
    Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) (Nat.le_add_right _ _)) _
  have eq := congrArg (fun n => n + s.pending) (client_score s r)
  let seen := s.observe r
  have unchanged (expect : Expectation) (actual : Response) :
      (failed id seen expect actual).1.pending = seen.pending ∧
      (failed id seen expect actual).1.seen = seen.seen ∧
      (failed id seen expect actual).1.waits = seen.waits := by
    cases expect <;> cases actual <;> exact ⟨rfl,rfl,rfl⟩
  obtain ⟨hp,hs,hw⟩ := unchanged l.expected r
  refine ⟨?_,?_,fun h => by cases h⟩
  · change (failed id seen l.expected r).1.pending + 0 < _
    rw [hp]; exact lower
  · change 2 * s.seen.length + 1 + s.waits + 1 + (failed id seen l.expected r).1.pending =
      2 * (failed id seen l.expected r).1.seen.length + 0 +
        (failed id seen l.expected r).1.waits + s.pending
    rw [hp,hs,hw]; exact eq

theorem client_delivery (fresh id child : Nat) (s : Trace) (l : Link) (rest : List Link)
    (cursor : Cursor) (r : Response) :
    Move ⟨.active id l rest (.answer cursor r),s⟩ (react fresh id child s cursor l rest r).1 := by
  unfold react
  cases agree : l.expected.agrees r with
  | false => exact failure_accounted _ _ _ _ _ _
  | true => exact continued _ _ _ _ _ _ _ agree

theorem forwarded (s : Actor) (child : Nat) (last : Bool) (r : Async.Outcome)
    (pending : s.log.pending > 0) : Move s (terminal s child last r).1 := by
  have eq := Nat.sub_add_cancel pending
  have less : s.log.pending - 1 < s.log.pending := Nat.lt_iff_add_one_le.mpr (Nat.le_of_eq eq)
  have lower := Nat.add_lt_add_right less s.port.credit
  have score : s.score + 1 + (s.log.pending - 1) = s.score + s.log.pending := by
    rw [Nat.add_right_comm,Nat.add_assoc,eq]
  cases last <;> cases r <;> exact ⟨lower,score,fun h => ⟨h,rfl⟩⟩

theorem advanced {fresh : Nat} {s t : Actor} {job : Job} {ops : List (AsyncEdge.Op Tag)}
    (ok : advance fresh s job = some (t,ops)) : Move s t := by
  obtain ⟨port,log⟩ := s
  obtain ⟨tag,r⟩ := job
  cases tag with
  | finish child last =>
    rw [advance] at ok
    obtain ⟨_,pending,ok⟩ := AsyncEdge.bind_some ok
    cases ok
    exact forwarded _ child last r (AsyncEdge.guard_true pending)
  | resume id =>
    cases port with
    | idle => cases ok
    | active request l rest command =>
      cases command with
      | answer => cases ok
      | pause source k =>
        rw [advance] at ok
        obtain ⟨_,same,ok⟩ := AsyncEdge.bind_some ok
        have eq : request = id := AsyncEdge.guard_true same
        subst request
        cases ok
        exact delivered fresh id log l rest source k r
  | client id child =>
    cases port with
    | idle => cases ok
    | active request l rest command =>
      cases command with
      | pause => cases ok
      | answer cursor response =>
        rw [advance] at ok
        obtain ⟨_,same,ok⟩ := AsyncEdge.bind_some ok
        obtain ⟨_,_,ok⟩ := AsyncEdge.bind_some ok
        have eq : request = id := AsyncEdge.guard_true same
        subst request
        have eq : (react fresh id child log cursor l rest response).1 = t :=
          congrArg Prod.fst (Option.some.inj ok)
        rw [← eq]
        exact client_delivery fresh id child log l rest cursor response

end JsProof.Test262.AsyncGeneratorQueue

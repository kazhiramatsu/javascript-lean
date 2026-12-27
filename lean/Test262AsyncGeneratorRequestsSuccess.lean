import Test262AsyncGeneratorRequestsEffects

/-!
Source sites are distinct. Their observed order is an actual permutation, giving the exact job count and ruling out double delivery. A completed execution containing any failed assertion refutes a passing execution at every budget.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorRequests
theorem Program.schedule (p : Program) :
    p.sites.length =
      match p with
      | .joined .. => 9
      | .nested .. => 8
      | .waiting .. => 6 := by cases p <;> rfl

theorem Program.distinct (p : Program) : p.sites.Nodup := by
  cases p <;> unfold Program.sites <;> dsimp only <;> decide

theorem site_distinct {xs ys : List Site} (perm : List.Perm xs ys) :
    ys.Nodup → xs.Nodup := by
  induction perm with
  | nil => exact id
  | cons x h ih =>
    intro ok
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp ok
    exact List.nodup_cons.mpr ⟨fun seen => fresh (h.mem_iff.mp seen),ih tail⟩
  | trans _ _ first last => exact fun ok => first (last ok)
  | swap x y rest =>
    intro ok
    obtain ⟨hx,tail⟩ := List.nodup_cons.mp ok
    obtain ⟨hy,short⟩ := List.nodup_cons.mp tail
    refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨fun h => hx (.tail _ h),short⟩⟩
    intro present
    cases present with
    | head => exact hx (.head _)
    | tail _ inTail => exact hy inTail

theorem Completed.once {p : Program} {jobs : List Job} {s : State} (h : Completed p jobs s) :
    (jobs.map site).Nodup := site_distinct h.sites p.distinct

theorem Program.check_iff (p : Program) : p.check = true ↔ p.Passes := by
  constructor
  · exact AsyncEdge.Driver.checked
  · rintro ⟨s,js,t,h⟩
    have n := (completed h).cost
    have run := (h.replay _).mpr (Nat.le_of_eq n)
    rw [check,AsyncEdge.Driver.check,run,Option.any_some]
    exact decide_eq_true h.accepted

theorem Program.refuted {p : Program} (bad : p.check = false) : ¬ p.Passes :=
  fun h => Bool.false_ne_true (bad.symm.trans (p.check_iff.mpr h))

theorem Program.failed {p : Program} {t : World} {n : Nat} (ran : p.driver.run n = some t)
    (wrong : ∃ c ∈ t.data.actor.log.witnesses, c.actual ≠ c.expected) : ¬ p.Passes := by
  apply AsyncEdge.Driver.refute ran
  intro valid
  obtain ⟨s,js,began,steps,_⟩ := AsyncEdge.Driver.sound ran
  obtain ⟨c,seen,bad⟩ := wrong
  exact bad ((completed (p := p) ⟨began,steps,valid⟩).assertions c seen)

end JsProof.Test262.AsyncGeneratorRequests

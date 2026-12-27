import Test262PromiseBarrierGate

/-!
Exact accounting of each transition. No publication can precede iterator exhaustion, and after publication all further successful transitions must be duplicate callback invocations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseBarrier
theorem Step.stable {g t : Gate} {c : Change} {s : Signal}
    (h : Step g c t s) {i : Nat} {v : Answer} (read : slot g.slots i = some (some v)) :
    slot t.slots i = some (some v) := by
  cases h with
  | reserve => exact slot_append read
  | close | duplicate => exact read
  | set p => exact (committed p).stable read

theorem Step.fresh {g t : Gate} {s : Signal} (h : Step g .reserve t s) :
    t.remaining = g.remaining + 1 ∧ t.looping = true ∧
    slot t.slots g.slots.length = some none ∧ s = .wait := by
  cases h with
  | reserve xs =>
    refine ⟨?_,rfl,slot_fresh xs,rfl⟩
    simp [Gate.remaining,holes_append]

theorem Step.end_loop {g t : Gate} {s : Signal} (h : Step g .close t s) :
    g.remaining = t.remaining + 1 ∧ t.looping = false ∧ t.slots = g.slots ∧ s = t.signal := by
  cases h
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem Step.call {g t : Gate} {i : Nat} {v : Answer} {s : Signal}
    (h : Step g (.set i v) t s) :
    (Committed g.slots t.slots i v ∧ t.looping = g.looping ∧
      g.remaining = t.remaining + 1 ∧ s = t.signal) ∨
    (t = g ∧ s = .duplicate ∧ ∃ old, slot g.slots i = some (some old)) := by
  cases h with
  | duplicate _ h => exact .inr ⟨rfl,rfl,_,h⟩
  | set h =>
    have k := committed h
    refine .inl ⟨k,rfl,?_,rfl⟩
    cases active : g.looping <;> simp [Gate.remaining,active,k.count]

theorem Step.publication {g t : Gate} {c : Change} {ys : List Answer}
    (h : Step g c t (.publish ys)) :
    g.remaining = 1 ∧ t.remaining = 0 ∧ t.looping = false ∧ t.slots = ys.map some := by
  have aux : g.remaining = t.remaining + 1 ∧ t.signal = .publish ys := by
    cases c with
    | reserve => cases h.fresh.2.2.2
    | close => exact ⟨h.end_loop.1,h.end_loop.2.2.2.symm⟩
    | set =>
      rcases h.call with ⟨_,_,cnt,signal⟩|⟨_,bad,_⟩
      · exact ⟨cnt,signal.symm⟩
      · cases bad
  obtain ⟨active,packed⟩ := publish_iff.mp aux.2
  have zero := (remaining_zero (g := t)).mpr ⟨active,ys,packed⟩
  exact ⟨aux.1.trans (congrArg Nat.succ zero),zero,active,packed⟩

theorem Step.before_exit {g t : Gate} {c : Change} {s : Signal}
    (h : Step g c t s) (loop : t.looping = true) : s.count = 0 := by
  cases s with
  | wait | duplicate => rfl
  | publish => rw [h.publication.2.2.1] at loop; cases loop

theorem Step.after_exit {g t : Gate} {c : Change} {s : Signal}
    (h : Step g c t s) (zero : g.remaining = 0) :
    t = g ∧ s = .duplicate ∧ ∃ i v, c = .set i v := by
  cases c with
  | reserve => cases h; cases zero
  | close => cases h; cases zero
  | set i v =>
    rcases h.call with ⟨_,_,bad,_⟩|⟨same,dup,_⟩
    · rw [zero] at bad; cases bad
    · exact ⟨same,dup,i,v,rfl⟩

def Gate.sent (g : Gate) : Nat := if g.remaining == 0 then 1 else 0

theorem Step.account {g t : Gate} {c : Change} {s : Signal} (h : Step g c t s) :
    g.sent + s.count = t.sent := by
  cases c with
  | reserve =>
    cases h
    rfl
  | close =>
    obtain ⟨p,_,_,q⟩ := h.end_loop
    rw [q,Gate.count_if]
    unfold Gate.sent
    rw [p]
    exact Nat.zero_add _
  | set =>
    rcases h.call with ⟨_,_,p,q⟩|⟨same,dup,_⟩
    · rw [q,Gate.count_if]
      unfold Gate.sent
      rw [p]
      exact Nat.zero_add _
    · rw [same,dup]
      rfl

end JsProof.Test262.PromiseBarrier

import Test262AsyncGeneratorDrainSound

/-!
Every derivable turn runs without a fuel parameter. Equivalent queue
layouts need only agree on the logical list and subscription.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000

namespace JsProof.Test262.AsyncGeneratorDrain
open Async (Outcome unitResult)

theorem Turn.unique {s e t rs u xs} (h : Turn s e t rs) (k : Turn s e u xs) :
    t = u ∧ rs = xs := by
  cases h with
  | queue | subscribe => cases k; exact ⟨rfl,rfl⟩
  | idle h | abrupt h | resume h =>
    cases k
    rename_i step
    obtain ⟨rfl,rfl⟩ := h.unique step
    exact ⟨rfl,rfl⟩

theorem enabled {s : State} {e view out} (h : Turn s.view e view out) :
    ∃ t rs, step s e = some (t,rs) := by
  obtain ⟨q,sub⟩ := s
  cases q with
  | idle =>
    change Turn ⟨[],sub⟩ _ _ _ at h
    cases h
    exact ⟨_,_,rfl⟩
  | waiting i v front rear =>
    change Turn ⟨.leave i v :: (front ++ rear.reverse),sub⟩ _ _ _ at h
    cases h with
    | queue => exact ⟨_,_,rfl⟩
    | abrupt | subscribe | resume =>
      unfold step
      dsimp only
      rw [AsyncEdge.allowed ⟨rfl,rfl⟩]
      exact ⟨_,_,rfl⟩

theorem complete {s : State} {e v out} (a : s.Valid) (h : Turn s.view e v out) :
    ∃ t, step s e = some (t,out) ∧ t.Valid ∧ t.view = v := by
  obtain ⟨t,rs,run⟩ := enabled h
  obtain ⟨b,ok⟩ := sound a run
  obtain ⟨eq,rfl⟩ := ok.unique h
  exact ⟨t,run,b,eq⟩

theorem step_iff {s : State} (valid : s.Valid) {event v out} :
    (∃ t, step s event = some (t,out) ∧ t.view = v) ↔ Turn s.view event v out := by
  constructor
  · rintro ⟨t,run,rfl⟩
    exact (sound valid run).2
  · intro h
    obtain ⟨t,run,_,eq⟩ := complete valid h
    exact ⟨t,run,eq⟩

end JsProof.Test262.AsyncGeneratorDrain

import FlowClassSlotLinks

/-! Capture a frame without restoring prior state. The continuation
    receives that exact store, including the descriptor and callback updates. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArgumentScripts.MapFlow
open Objects DescriptorScripts
open Flow.Linear (effect machine sequence fetch insist emit)
open Flow.Linear.Commands (receipt)
open Flow (Runs)

def capture (x : Code Focus) : Code Frame :=
  x.bind fun r => .read fun h => .done (frame r h)

theorem captured {x h m t} :
    Runs machine (capture x) h m t ↔ Move x h m ∧ m.heap = t := by
  rw [capture,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨r,u,ran,done⟩
    cases done with
    | read last => cases last; exact ⟨ran,rfl⟩
  · rintro ⟨ran,rfl⟩
    exact ⟨focus m,m.heap,ran,.read .done⟩

theorem capture_bind {A : Type} {x h a t} {k : Frame → Code A} :
    Runs machine ((capture x).bind k) h a t ↔
      ∃ m, Move x h m ∧ Runs machine (k m) m.heap a t := by
  rw [Flow.Runs.bind_iff]
  constructor
  · rintro ⟨m,u,run,tail⟩
    obtain ⟨ran,rfl⟩ := captured.mp run
    exact ⟨m,ran,tail⟩
  · rintro ⟨m,ran,tail⟩
    exact ⟨m,m.heap,captured.mpr ⟨ran,rfl⟩,tail⟩

end JsProof.Test262.ArgumentScripts.MapFlow

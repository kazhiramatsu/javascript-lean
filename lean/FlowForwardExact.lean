import FlowForwardBack
import FlowForwardAgreement

/-! For either direction of the comparison the input world, argument
values and initial heap are fixed. A result exists in the reference
semantics exactly when the source algorithm produces that completion
with that heap, restoring the caller's environment and receiver. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Forward
open Objects.FunctionDispatch.Effects (Method)
open Observation (Match Reflects exit)

variable {s t : World} {m : Module} {r : Objects.Completion Val} {q : Input}
  {target arg array : Val} {method : Method}

theorem agrees {p : Action Val}
    {ref : Nat → Nat → Heap → Option (Objects.Outcome Slots Val)}
    (back : Reflects m s p (fun f => ref f f) (fun _ => id))
    (replay : ∀ f b, Match (system m) s s.heap p (ref f b s.heap) id) :
    Runs (system m) p s (exit id r) t ↔
      t = {s with heap := t.heap} ∧ ∃ f b, ref f b s.heap = some (r,t.heap) := by
  constructor
  · intro ran
    obtain ⟨same,n,all⟩ := back s.heap r t ran
    refine ⟨same,n,n,?_⟩
    have hit := all n (Nat.le_refl _)
    cases r <;> exact hit
  · rintro ⟨eq,f,b,hit⟩
    have ran := replay f b r t.heap hit
    rw [← eq] at ran
    exact ran

theorem run_iff :
    Runs (system m) (run (active m) arg q target) s (exit id r) t ↔
      t = {s with heap := t.heap} ∧ ∃ f b,
        reference m s f b arg q target s.heap = some (r,t.heap) :=
  agrees (ref := fun f b => reference m s f b arg q target) (Back.run m s arg q target)
    (fun f b => Replay.run m s f _ _ _ _ b)

theorem apply_iff :
    Runs (system m) (applyWith (active m) method target arg array) s (exit id r) t ↔
      t = {s with heap := t.heap} ∧ ∃ f b,
        referenceApply m s f b method target arg array s.heap = some (r,t.heap) :=
  agrees (ref := fun f b => referenceApply m s f b method target arg array)
    (Back.applyWith m s method target arg array) (fun f b => Replay.applyWith m s f _ _ _ _ _ b)

theorem traces_iff :
    Runs (system m) (applyWith (active m) method target arg array) s (exit id r) t ↔
      t = {s with heap := t.heap} ∧ ∃ f b,
        VM.Trace (Profile.expand (referenceInvoke m s f))
          (VM.start (applyWith (Profile.arrayLike (enabled m) (Callback.opsFor m s f).base b)
            method target arg array) s.heap)
          (VM.start (.done (exit id r)) t.heap) := by
  rw [apply_iff]
  exact and_congr_right fun _ => exists_congr fun _ => exists_congr fun _ => Profile.apply_iff.symm

theorem target_called {i j : Nat} {v : Val} (on : enabled m s.heap i = true) :
    Runs (system m) (applyWith (active m) method (.object i) arg (.object j)) s (.ok v) t ↔
    t = {s with heap := t.heap} ∧
      ∃ f b xs h, Objects.FunctionDispatch.Effects.Collected (Callback.opsFor m s f).base
          s.heap j b xs h ∧
        referenceInvoke m s f h i arg xs = some (.normal v,t.heap) := by
  rw [show Except.ok v = exit id (.normal v) from rfl,apply_iff]
  exact and_congr_right fun _ => exists_congr fun _ => exists_congr fun _ =>
    Objects.FunctionDispatch.Effects.returned_iff on

theorem failed_stage {i j : Nat} {err : Option Val} (on : enabled m s.heap i = true) :
    Runs (system m) (applyWith (active m) method (.object i) arg (.object j)) s
        (exit id (Objects.FunctionDispatch.Effects.failure err)) t ↔
    t = {s with heap := t.heap} ∧ ∃ f b,
      Objects.FunctionDispatch.Effects.Failed (Callback.opsFor m s f).base s.heap j b err t.heap ∨
        ∃ xs h, Objects.FunctionDispatch.Effects.Collected (Callback.opsFor m s f).base
            s.heap j b xs h ∧
          referenceInvoke m s f h i arg xs = some (Objects.FunctionDispatch.Effects.failure err,t.heap) := by
  rw [apply_iff]
  exact and_congr_right fun _ => exists_congr fun _ => exists_congr fun _ =>
    Objects.FunctionDispatch.Effects.aborted_iff on

end JsProof.Flow.Forward

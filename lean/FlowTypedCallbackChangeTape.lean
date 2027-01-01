import FlowTypedCallbackChangeRead

/-! Compose concrete mutations and postconditions over a single backing
store. Splitting a trace retains the exact intermediate heap and bytes. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedCallbackChangeComposition
open TypedCallbackChange
open TypedArrayWrite (Layout fromView fromHeap)
open TypedArrayUpdate (Image image)
open Objects.Assign (indexKey)
open GeneratorMeta (V)
open Flow.Linear (Code machine effect store sequence lookup_eq continue_eq expansion)
open Flow.VM (start)
variable {S : Type} {c : Layout} {s t : TypedArrayWrite.State S}
  {i : Nat} {v : V} {step : Step} {xs ys : List Step}

def Replay (c : Layout) (s : TypedArrayWrite.State S) (steps : List Step)
    (t : TypedArrayWrite.State S) : Prop :=
  Flow.VM.Trace expansion (start (Flow.Series.compile (command c) steps) s) (start (.done ()) t)

theorem replay_iff : Replay c s xs t ↔ TypedCallbackChange.Trace c s xs t := by
  rw [Replay,Flow.VM.execution_iff]
  induction xs generalizing s with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun eq => eq ▸ TypedCallbackChange.Trace.nil,fun ran => by cases ran; rfl⟩
  | cons x xs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨u,one,more⟩
      exact .next (command_iff.mp one) (ih.mp more)
    · intro ran
      cases ran with
      | next one more => exact ⟨_,command_iff.mpr one,ih.mpr more⟩

theorem append_iff : Replay c s (xs ++ ys) t ↔ ∃ u, Replay c s xs u ∧ Replay c u ys t :=
  Flow.Series.trace_append

theorem Replay.unique {u : TypedArrayWrite.State S} (one : Replay c s xs t)
    (two : Replay c s xs u) : t = u :=
  Option.some.inj ((Flow.Linear.store_trace.mp one).symm.trans (Flow.Linear.store_trace.mp two))

def SnapshotRead (c : Layout) (s : TypedArrayWrite.State S) (xs : List Step) (i : Nat) (v : V) :=
  ∃ t, Replay c s xs t ∧ Flow.VM.Trace expansion (start (probe c i) t) (start (.done v) t)

theorem snapshot_iff : SnapshotRead c s xs i v ↔
    ∃ t, TypedCallbackChange.Trace c s xs t ∧ ReadAt c t i v :=
  ⟨fun ⟨t,history,atNow⟩ => ⟨t,replay_iff.mp history,(probe_iff.mp atNow).1⟩,
    fun ⟨t,history,atNow⟩ => ⟨t,replay_iff.mpr history,probe_iff.mpr ⟨atNow,rfl⟩⟩⟩

end JsProof.Test262.TypedCallbackChangeComposition

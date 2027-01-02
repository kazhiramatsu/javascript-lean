import FlowTypedCtorCopyLane

/-! Refuse a mismatched content type before any conversion or store.
A successful route retains the exact length, element kind and address
of the resulting view. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorCopyComposition
open TypedCtorCopy
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Copy (Path Route target geometry plan plan_iff normal)
open Objects.TypedArrays.Transfer (lane rawCopy)
open Objects.DataViews (Bytes zeros)
open TypedArrayResize (format)
open TypedFill (Same)
open TypedArrayFamily (Factory Features)
open DataViewFlow (Trace)
open Flow.Linear (Code machine expansion fetch require isolate isolate_iff)
open Flow (Runs)
variable {w dst : Witness} {le : Bool} {d e : Element} {f : Factory}
  {n i : Nat} {h k s t : Bytes} {p : TypedCtorCopy.Program}
open Objects.TypedArrays.Construction (Initialized)
open Flow.Linear (require_iff)
open Flow.TypedTransfer (clone clone_iff clone_agrees)

def movement (w : Witness) (e : Element) (le : Bool) : Route → Code Bytes Unit
  | .cloned len => clone w (target e len destination) 0
  | .converted len => convert w (target e len destination) le 0 len
  | .invalid | .mismatch _ => .blocked "no transfer"

def transfer (w : Witness) (e : Element) (le : Bool) : Code Bytes (Objects.Completion Witness) :=
  let route := plan w e
  match route with
  | .invalid | .mismatch _ => .done .typeError
  | .cloned _ | .converted _ =>
    (movement w e le route).bind fun _ => .done (route.reply e destination)

theorem mismatch (route : plan w e = .mismatch n) :
    Trace (transfer w e le) s .typeError s := by
  rw [transfer]
  dsimp only
  rw [route]
  exact .refl

theorem no_write (failed : Trace (transfer w e le) s .typeError t) : s = t := by
  rw [Trace,Flow.VM.execution_iff,transfer] at failed
  dsimp only at failed
  cases route : plan w e <;> rw [route] at failed
  · cases failed; rfl
  · cases failed; rfl
  · obtain ⟨_,_,_,bad⟩ := Runs.bind_iff.mp failed
    cases bad
  · obtain ⟨_,_,_,bad⟩ := Runs.bind_iff.mp failed
    cases bad

theorem normal_run (init : Initialized e (.copy w) (geometry n)) :
    Trace (transfer w e le) s (.normal (target e n destination)) t ↔
      Trace (movement w e le (plan w e)) s () t := by
  rw [Trace,Flow.VM.execution_iff,transfer,Trace,Flow.VM.execution_iff]
  dsimp only
  rcases normal.mpr init with route | route <;> rw [plan_iff.mpr route] <;>
    rw [Runs.bind_iff] <;> constructor
  · rintro ⟨⟨⟩,_,move,done⟩; cases done; exact move
  · exact fun move => ⟨(),_,move,.done⟩
  · rintro ⟨⟨⟩,_,move,done⟩; cases done; exact move
  · exact fun move => ⟨(),_,move,.done⟩

theorem invoke (ok : Written w e n le h) (same : Same s zeros) :
    ∃ last, Trace (transfer w e le) s (.normal (target e n destination)) last ∧ Same last h := by
  cases ok with
  | cloned path copied =>
    have eq : h = rawCopy w (target e n destination) 0 zeros := copied.transfer.exact
    cases eq
    refine ⟨_,(normal_run (normal.mp (.inl path))).mpr ?_,clone_agrees same _ _ _⟩
    rw [plan_iff.mpr path,movement,Trace,clone_iff]
  | converted path steps =>
    obtain ⟨last,run,equal⟩ := realize steps same
    refine ⟨last,(normal_run (normal.mp (.inr path))).mpr ?_,equal⟩
    rw [plan_iff.mpr path]
    exact Flow.VM.execution_iff.mpr run

theorem observed (init : Initialized e (.copy w) (geometry n))
    (apart : w.view.buffer ≠ destination+1) (same : Same s zeros)
    (exec : Trace (transfer w e le) s (.normal (target e n destination)) t) :
    (∃ image, CopiedValues w e n le image ∧ Same t image) ∧
    (∀ i, t w.view.buffer i = s w.view.buffer i) ∧
    (∀ i, i < n → readAt (target e n destination) le i t = TypedArrayResize.zeroValue e) := by
  obtain ⟨image,ready⟩ := copied init apart le
  obtain ⟨last,realized,equal⟩ := invoke ready.executed same
  rw [Trace,Flow.Linear.trace_iff] at exec realized
  cases Option.some.inj (exec.symm.trans realized)
  exact ⟨⟨_,ready,equal⟩,fun i => (equal _ i).trans ((ready.stable i).trans (same _ i).symm),
    fun i hit => (same_read equal _ _ i).trans (ready.returned i hit)⟩

end JsProof.Test262.TypedCtorCopyComposition

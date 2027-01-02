import FlowTypedCtorCopyPrototype
import Test262TypedCtorCopy

/-! Prepare a single actual byte image for all inner visits. The
verified source is a relational zero fill. Its deterministic VM image
agrees at every address, including outside the view. -/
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
open TypedArrayFactoryComposition (followed required)
open TypedCtorNewComposition (executeAt executeAt_iff expect expect_iff inherited inherited_iff)
open TypedArrayFamily (address)
open TypedArrayStates (targetId bufferId)
open TypedCtorNew (parent fresh)
open TypedCtorProto (calls)
open Objects.SpeciesConstructor (ctorKey)
variable {sep empty : Bool}
open TypedCtorNewComposition (attach attach_iff)
open TypedFill (prepare)

def donor (p : TypedCtorCopy.Program) (e : Element) (f : Factory) (le : Bool) : Code Unit Bytes :=
  let kind := sourceKind p e
  let sample := sample p e
  let w := source p e f
  (prepare sample kind f le).bind fun image =>
    (attach kind (sample.snapshot kind f le image)).bind fun _ =>
      require (w.length = some p.count ∧ w.id ≠ destination ∧ w.view.buffer ≠ destination+1)
        (.done image)

theorem donor_iff :
    Trace (donor p e f le) () s () ↔
    Trace (prepare (sample p e) (sourceKind p e) f le) () s () ∧
      TypedCtorNew.Projected (sourceKind p e)
        ((sample p e).snapshot (sourceKind p e) f le s) ∧
      (source p e f).length = some p.count ∧
      (source p e f).id ≠ destination ∧ (source p e f).view.buffer ≠ destination+1 := by
  rw [donor]
  dsimp only
  rw [Trace,Flow.VM.execution_iff,Runs.bind_iff]
  constructor
  · rintro ⟨_,⟨⟩,init,more⟩
    obtain ⟨⟨⟩,⟨⟩,placed,next⟩ := Runs.bind_iff.mp more
    obtain ⟨checks,done⟩ := Flow.Linear.require_iff.mp next
    cases done
    exact ⟨Flow.VM.execution_iff.mpr init,(attach_iff rfl).mp
      (Flow.VM.execution_iff.mpr placed),checks⟩
  · rintro ⟨ready,ordinary,checks⟩
    exact ⟨s,(),Flow.VM.execution_iff.mp ready,Runs.bind_iff.mpr
      ⟨(),(),Flow.VM.execution_iff.mp ((attach_iff rfl).mpr ordinary),
        Flow.Linear.require_iff.mpr ⟨checks,.done⟩⟩⟩

theorem donor_ready (run : Trace (donor p e f le) () s ()) :
    SourceReady p e f le ∧ Same s zeros := by
  obtain ⟨prepared,_,checks⟩ := donor_iff.mp run
  have filled := TypedFill.prepared prepared
  have ready : TypedArrayIndex.Prepared (sample p e) (sourceKind p e) f le zeros :=
    ⟨filled.allocated,filled.length,TypedSpeciesDestination.zero_filled _ _ _ _,
      filled.host,filled.isolated⟩
  obtain ⟨image,constructed,same⟩ := TypedFill.realize ready
  rw [Trace,Flow.Linear.trace_iff] at prepared constructed
  cases Option.some.inj (prepared.symm.trans constructed)
  exact ⟨⟨ready,TypedCtorNew.projected _ _ rfl,checks⟩,same⟩

theorem donor_exists (ok : SourceReady p e f le) :
    ∃ image, Trace (donor p e f le) () image () ∧ Same image zeros := by
  obtain ⟨ready,_,checks⟩ := ok
  obtain ⟨image,prepare,same⟩ := TypedFill.realize ready
  exact ⟨image,donor_iff.mpr ⟨prepare,TypedCtorNew.projected _ _ rfl,checks⟩,same⟩

def first : Donor → Bool
  | .fixed => true
  | _ => false

def trial (p : TypedCtorCopy.Program) (e : Element) (f : Factory) (le : Bool) (s : Bytes)
    (_ : Factory) (d : Element) : Code Unit Unit :=
  let w := source p e f
  match p.post with
  | .shape n sep => shape w d n le s (first p.donor) sep
  | .prototype empty => prototype w d p.count le s empty
  | .typeError => reject w d p.count le s

theorem trial_iff (same : Same s zeros) {g : Factory} :
    Trace (trial p e f le s g d) () () () ↔ Verified p e f le d := by
  rw [trial.eq_def,Verified]
  dsimp only
  cases p.post with
  | shape => exact shape_iff same
  | prototype => exact prototype_iff same
  | typeError => exact reject_iff

end JsProof.Test262.TypedCtorCopyComposition

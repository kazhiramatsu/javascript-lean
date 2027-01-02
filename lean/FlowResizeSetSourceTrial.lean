import FlowResizeSetSourceBoundary
import FlowResizePacketBatch
import FlowResizePairs
import Test262TypedRABSetSourceStage

/-! Initialize both sides and classify every pair, including those
skipped for differing content types. The continuation receives the
actual source block after the seed writes. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeSetSource
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Species (big)
open Objects.Resizable (Block)
open Objects.DataViews (Bytes zeros)
open IteratorResize (Buffer Region Image owner extent)
open IteratorResizeEdit (cell pack unpackCells)
open TypedRABSetSource (Row entries dst initial buffer combine offset toIndex)
open ByteConversions (Column)
open Flow.Linear (Code machine fetch fetch_runs require require_iff)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e d : Element} {fixed le : Bool} {r : Region} {s : Buffer} {b u : Block}
  {h t : Bytes} {a w : Witness} {i : Nat} {x : Option Nat} {xs ys : Row} {vs : Column}
open TypedRABSetSource (begin Command)
open ResizePairs (Classified classified_iff pair matched)
open TypedArrayResize (format)
open Flow.Linear (isolate isolate_iff)
open IteratorResizeCallback (emitted)
open ForOf.Resize (constructors)

abbrev File := TypedRABSetSource.Script
variable {p : File} {derived : Bool}

structure Start (p : File) (fixed le : Bool) (d e : Element) (b : Block) : Prop where
  full : (TypedRABOrigin.full.view e).offset % e.bytes = 0 ∧
    (TypedRABOrigin.full.view e).Fits (p.setup.initial * e.bytes)
  helper : ∀ derived i, Trace (ResizeAccess.convert e derived i) () (emitted (format e).big i) ()
  seeded : ∃ s, ResizeOrigin.Edited (IteratorStable.empty p.setup.initial) e le
    (extent e p.setup.initial zeros) (.write p.seed) s b ∧ pack s = (begin p).source
  built : Trace (view fixed d) (buffer fixed d) (.ok (dst fixed d)) (buffer fixed d)
  scene : Scene fixed e d le (begin p) b zeros
  target : Classified d
  source : Classified e

def Visit (p : File) (fixed le : Bool) (d e : Element) :=
  ∃ b, Start p fixed le d e b ∧
    (big e = big d → Path p.setup.views fixed e d le (begin p) b zeros p.commands)

theorem visit_iff : Visit p fixed le d e ↔ TypedRABSetSource.Visit p fixed le d e := by
  constructor
  · rintro ⟨b,ready,body⟩
    obtain ⟨s,edit,eq⟩ := ready.seeded
    refine ⟨ready.full,ResizePacket.helper_iff.mp ready.helper,s,b,ResizeOrigin.edited_iff.mp edit,
      eq,view_iff.mp ready.built,scene_iff.mp ready.scene,classified_iff.mp ready.target,
      classified_iff.mp ready.source,?_⟩
    by_cases same : big e = big d
    · exact .copy same (path_iff.mp (body same))
    · exact .skip same
  · rintro ⟨full,helper,s,b,edit,eq,build,scene,target,source,body⟩
    refine ⟨b,⟨full,ResizePacket.helper_iff.mpr helper,⟨s,ResizeOrigin.edited_iff.mpr edit,eq⟩,
      view_iff.mpr build,scene_iff.mpr scene,classified_iff.mpr target,classified_iff.mpr source⟩,?_⟩
    intro same
    cases body with
    | skip diff => exact (diff same).elim
    | copy _ ok => exact path_iff.mpr ok

def setup (p : File) (fixed derived : Bool) (d e : Element) (body : Code Unit Unit) :
    Code Unit Bool :=
  (isolate (IteratorStable.empty p.setup.initial) (ResizeOrigin.edit e (.write p.seed))).bind fun _ =>
  (isolate (buffer fixed d) (view fixed d)).bind fun _ => pair derived d e body

theorem start_runs (small : p.setup.initial ≤ 8) (ok : Start p fixed le d e b)
    {body : Code Unit Unit} (running : big e = big d → Runs machine body () () ()) :
    Runs machine (setup p fixed derived d e body) () (decide (big d = big e)) () := by
  obtain ⟨s,edited,_⟩ := ok.seeded
  exact Runs.bind_iff.mpr ⟨_,_,isolate_iff.mpr
    ⟨ResizeOrigin.edited (IteratorStable.empty_image e le small) edited,rfl⟩,
    Runs.bind_iff.mpr ⟨_,_,isolate_iff.mpr ⟨Flow.VM.execution_iff.mp ok.built,rfl⟩,
      matched ok.target ok.source (fun same => running same.symm)⟩⟩

end JsProof.Test262.ResizeSetSource

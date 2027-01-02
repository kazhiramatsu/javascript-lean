import FlowResizeBatchUpdates
import FlowResizeRangesBoth

/-! Reverse and fill go through value conversion. copyWithin moves
bytes directly. Compare both edition-specific VM traces to the exact
byte image obtained by the reference copy. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeBatch
open IteratorResize (Buffer Region Image owner extent span)
open IteratorResizeCallback (emitted cells)
open IteratorResizeEdit (Job Memory memory)
open TypedRABBatch (Update Motion)
open ForOf.Resize (scalar conversion)
open Flow.Linear (isolate isolate_iff require require_iff)
open TypedArrayResize (format)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open GeneratorMeta (V)
open Flow.Linear (Code effect machine)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e : Element} {le big : Bool} {r : Region} {j : Job}
  {s t u : Buffer} {b d z : Block} {h w : Memory}
  {n i x : Nat} {caught : Bool} {motion : Motion} {a : Update}
open TypedRABBatch (moved backing)
open ResizeRanges (Both both_iff)
open Flow.TypedRanges (Moves copy copied)
variable {c : Objects.ArrayRange.Copy}

def Copied (r : Region) (b : Block) (e : Element) (c : Objects.ArrayRange.Copy) (n : Nat) :=
  let out := (backing r b e c n).data
  Moves (copy (r.view e) c n) b.data out ∧ Both (r.view e) c n b.data out

theorem copied_iff : Copied r b e c n ↔ TypedRABBatch.Transferred r b e c n :=
  ⟨fun h => ⟨h.2.changed,(both_iff.mp h.2).1,(both_iff.mp h.2).2⟩,
   fun h => ⟨copied.mpr rfl,both_iff.mpr ⟨h.es25,h.es26⟩⟩⟩

def Executed (r : Region) (s : Buffer) (e : Element) (le : Bool)
    (b : Block) (n : Nat) (t : Buffer) (d : Block) : Motion → Prop
  | .values seq => Updated r e le s b seq t d
  | .bytes c => Copied r b e c n ∧ t = moved r s c n ∧ d = backing r b e c n

theorem executed_iff :
    Executed r s e le b n t d motion ↔ TypedRABBatch.Executed r s e le b n t d motion := by
  cases motion with
  | values => exact updated_iff
  | bytes => exact and_congr copied_iff Iff.rfl

def execute (r : Region) (e : Element) (n : Nat) : Motion → Code Buffer Unit
  | .values seq => .read fun s =>
    (isolate (memory s) (Flow.Series.compile (issue r e) seq)).bind fun pair =>
      .write pair.2.extra (.done ())
  | .bytes c => .read fun s => .write (moved r s c n) (.done ())

theorem executes (ok : Executed r s e le b n t d motion) :
    Runs machine (execute r e n motion) s () t := by
  cases motion with
  | values =>
    exact .read (Runs.bind_iff.mpr ⟨_,_,
      isolate_iff.mpr ⟨Flow.VM.execution_iff.mp (updates ok),rfl⟩,.write .done⟩)
  | bytes =>
    rw [ok.2.1]
    exact .read (.write .done)

end JsProof.Test262.ResizeBatch

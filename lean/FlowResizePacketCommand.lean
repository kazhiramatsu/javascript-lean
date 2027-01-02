import FlowLinearPaired
import FlowTypedResizeMemory
import Test262IteratorResizeEditCompact

/-! Compile commands operating on a live buffer to a sequence over
the compact packet representation. A physical image must exist at
every boundary, including the final state of the empty sequence. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizePacket
open IteratorResize (Buffer Region Image owner extent span)
open IteratorResizeCallback (emitted cells)
open IteratorResizeEdit (Packet pack unpackCells)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Flow.Linear (Code machine isolate isolate_iff)
open Flow (Runs)
open TypedResizeComposition (snapshot snapshot_iff)
open DataViewFlow (Trace)
variable {C : Type} {e : Element} {le : Bool} {u v w : Packet} {b d z : Block}
  {a : C} {xs ys : List C}

structure Language (C : Type) (e : Element) (le : Bool) where
  legal : C → Bool
  instruction : C → Code Buffer Unit
  action : Buffer → Block → C → Buffer → Block → Prop
  execute : ∀ {s b a t d}, Image e le s b → action s b a t d →
    Runs machine (instruction a) s () t

variable {L : Language C e le}

def tick (L : Language C e le) (a : C) : Code Packet Unit :=
  Flow.Linear.insist (L.legal a) <| .read fun u =>
    (isolate (unpackCells u) (L.instruction a)).bind fun result =>
      .write (pack result.2) (.done ())

structure Step (L : Language C e le) (u : Packet) (b : Block)
    (a : C) (v : Packet) (d : Block) : Prop where
  allowed : L.legal a = true
  action : ∃ t, L.action (unpackCells u) b a t d ∧ v = pack t
  stored : Trace (snapshot e le (unpackCells v) d) () () ()

theorem next (image : Image e le (unpackCells u) b) (one : Step L u b a v d) :
    Runs machine (tick L a) u () v := by
  obtain ⟨legal,⟨t,act,rfl⟩,_⟩ := one
  rw [tick,legal]
  exact .read (Runs.bind_iff.mpr ⟨_,_,isolate_iff.mpr ⟨L.execute image act,rfl⟩,.write .done⟩)

def model (L : Language C e le) : Flow.Linear.Paired.Program Packet Block C where
  valid u b := Trace (snapshot e le (unpackCells u) b) () () ()
  step := Step L
  code := tick L
  projects ok one := next (snapshot_iff.mp ok) one

def Route (L : Language C e le) := Flow.Linear.Paired.Path (model L)

end JsProof.Test262.ResizePacket

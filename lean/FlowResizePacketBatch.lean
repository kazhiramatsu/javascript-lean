import FlowResizePacketPath
import FlowTypedRABHelper
import FlowTypedArrayVisits

/-! Every constructor runs the entire projected script from a fresh
packet. Preserve the per-constructor helper checks independently of
the visit order and the eventual physical image. -/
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
open IteratorLocate (helper)
open TypedArrayResize (format)
open TypedArrayVisits (visit visit_iff)
open TypedArrayFamily (Visits visits_iff)
open Objects.DataViews (zeros)
variable {group : ∀ e : Element, Language C e le} {n : Nat} {kinds : List Element}

def initial (n : Nat) := pack (IteratorStable.empty n)

def Completed (n : Nat) (xs : List C) (L : Language C e le) :=
  (∀ derived i, Trace (ResizeAccess.convert e derived i) () (emitted (format e).big i) ()) ∧
  ∃ v d, Route L (initial n) (extent e n zeros) xs v d

theorem helper_iff :
    (∀ derived i, Trace (ResizeAccess.convert e derived i) () (emitted (format e).big i) ()) ↔
    (∀ derived i, helper e derived i = some (emitted (format e).big i)) :=
  forall_congr' fun _ => forall_congr' fun _ => ResizeAccess.convert_iff

def execute (n : Nat) (xs : List C) (L : Language C e le) : Code Unit Unit :=
  (isolate (initial n) (Flow.Series.compile (tick L) xs)).bind fun _ => .done ()

theorem executes {L : Language C e le} (run : Completed n xs L) :
    Trace (execute n xs L) () () () := by
  obtain ⟨_,v,d,path⟩ := run
  rw [execute,Trace,Flow.VM.execution_iff,Runs.bind_iff]
  exact ⟨_,_,isolate_iff.mpr ⟨Flow.VM.execution_iff.mp (trace path),rfl⟩,.done⟩

def Batch (n : Nat) (xs : List C) (group : ∀ e : Element, Language C e le) (kinds : List Element) :=
  Trace (visit (fun e => execute n xs (group e)) kinds) () kinds () ∧
  Visits (fun e => Completed n xs (group e)) kinds

theorem batch_iff {goal : Element → Prop}
    (ok : ∀ e, Completed n xs (group e) ↔ goal e) :
    Batch n xs group kinds ↔ Visits goal kinds := by
  rw [Batch,visit_iff,visits_iff,visits_iff]
  constructor
  · exact fun run e mem => (ok e).mp (run.2 e mem)
  · intro run
    have each := fun e (mem : e ∈ kinds) => (ok e).mpr (run e mem)
    exact ⟨⟨rfl,fun e mem => executes (each e mem)⟩,each⟩

end JsProof.Test262.ResizePacket

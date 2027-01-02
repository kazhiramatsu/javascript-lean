import FlowResizeSpanChange
import FlowTypedResizeMemory
import FlowTypedStorageGetter

/-! A length expression used as the second argument is read before
valueOf changes capacity. The next species call receives the resulting
block, where every live byte range agrees with the updated image. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeSpan
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Window (Request Method Span Prepared)
open Objects.Resizable (Block)
open IteratorResize (Region Buffer extent written)
open IteratorResizeCallback (State Memory cells)
open IteratorSearch (Edit argument update)
open TypedRABSpan (Side Piece ops request cut)
open Flow.Linear (Code machine effect require require_iff isolate)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e : Element} {le : Bool} {r : Region} {s : Buffer} {a : Edit}
  {m : Method} {p : Side} {b t : Block} {c : Piece} {n : Nat}
open TypedResizeComposition (snapshot snapshot_iff)
open TypedStorage (Returned returned_iff)
open TypedArrayBrands (number)
open Flow.TypedWindows (prepare)
variable {q : Request} {w : Witness} {x : Span} {id : Nat}

def applyEdit (a : Edit) (w : Witness) (q : Request) (id n : Nat) :
    Code Block (Objects.Completion Span × Memory) :=
  (isolate IteratorSearch.start (prepare (port a) w q)).bind fun out =>
    match out.1 with
    | .normal _ => (change id n).bind fun _ => .done out
    | _ => .done out

theorem applied_iff :
    Trace (applyEdit a w q id n) b (.normal x,update IteratorSearch.start) t ↔
      Captured a w q x ∧ Trace (change id n) b () t := by
  rw [applyEdit,Trace,Flow.VM.execution_iff,Runs.bind_iff]
  constructor
  · rintro ⟨⟨status,h⟩,mid,read,tail⟩
    obtain ⟨op,rfl⟩ := Flow.Linear.isolate_iff.mp read
    cases status with
    | normal y =>
      obtain ⟨⟨⟩,out,ran,last⟩ := Runs.bind_iff.mp tail
      cases last
      exact ⟨Flow.VM.execution_iff.mpr op,Flow.VM.execution_iff.mpr ran⟩
    | typeError | throwValue => cases tail
  · rintro ⟨op,wrote⟩
    exact ⟨(.normal x,update IteratorSearch.start),b,
      Flow.Linear.isolate_iff.mpr ⟨Flow.VM.execution_iff.mp op,rfl⟩,
      Runs.bind_iff.mpr ⟨(),t,Flow.VM.execution_iff.mp wrote,Runs.done_iff.mpr ⟨rfl,rfl⟩⟩⟩

structure Effect (m : Method) (r : Region) (s : Buffer) (p : Side) (a : Edit)
    (e : Element) (le : Bool) (b t : Block) : Prop where
  measured : (r.record e b).length = r.length s.size
  getter : p = .first .length → Returned ⟨e,(r.view e).offset,(r.view e).fixed⟩
    (.live b.size) .length (number (cells r s))
  setup : Trace (applyEdit a (r.record e b) (request m (cells r s) p) 0 (a.size*e.bytes)) b
    (.normal (cut m r.count (cells r s) a p),update IteratorSearch.start) t
  changed : Converted a
  memory : Trace (snapshot e le (s.after a.size) t) () () ()

theorem effect_iff : Effect m r s p a e le b t ↔ TypedRABSpan.Effect m r s p a e le b t := by
  constructor
  · intro h
    obtain ⟨ready,resize⟩ := applied_iff.mp h.setup
    obtain ⟨index,shrunk⟩ := change_iff.mp resize
    exact ⟨h.measured,fun eq => returned_iff.mp (h.getter eq),captured_iff.mp ready,
      converted_iff.mp h.changed,index,shrunk,snapshot_iff.mp h.memory⟩
  · intro h
    exact ⟨h.measured,fun eq => returned_iff.mpr (h.getter eq),
      applied_iff.mpr ⟨captured_iff.mpr h.setup,change_iff.mpr ⟨h.numeric,h.resize⟩⟩,
      converted_iff.mpr h.changed,snapshot_iff.mpr h.memory⟩

end JsProof.Test262.ResizeSpan

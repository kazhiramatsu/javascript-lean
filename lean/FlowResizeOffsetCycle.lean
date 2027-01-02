import FlowResizeOffsetResult

/-! The source has two shrink-and-restore cycles on a single block.
The offset object runs inside each call after the zero-length
snapshot. Its result is the capacity visible to the species call. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeOffset
open TypedRABOffset (Want extent clipped restore)
open Objects.Resizable (Block resized)
open TypedArrayStates (bufferId targetId)
open TypedRABCallback (source home selected)
open TypedSpecies (resultId)
open TypedArrayBrands (number)
open TypedStorage (Returned returned_iff)
open TypedRABSpan (request)
open ResizeLength (Built built_iff)
open TypedSpeciesComposition (allocate allocate_iff)
open Flow.Linear (Code machine effect require require_iff isolate ask ask_iff)
open Flow (Runs)
open DataViewFlow (Trace)
variable {p : TypedRABOffset.Program} {b : Block} {c : Option Nat} {q : Want}
open TypedResizeComposition (adjust adjust_iff)
open IteratorSearch (update)

def argument (p : TypedRABOffset.Program) (c : Option Nat) :=
  ResizeSpan.applyEdit p.edit (p.gone c) (request .subarray 0 (.first .omitted)) bufferId p.edit.size

structure Cycle (p : TypedRABOffset.Program) (b : Block) (c : Option Nat) (q : Want) : Prop where
  shrink : Trace (adjust bufferId 0 true) b true (resized bufferId b 0)
  grow : Trace (argument p c) (resized bufferId b 0)
    (.normal (clipped c),update IteratorSearch.start) (restore p b)
  size : (restore p b).size = p.capacity
  result : ResultView p c q

theorem cycle_iff : Cycle p b c q ↔ TypedRABOffset.Cycle p b c q := by
  constructor
  · intro h
    obtain ⟨_,run⟩ := ResizeSpan.applied_iff.mp h.grow
    obtain ⟨index,updated⟩ := ResizeSpan.change_iff.mp run
    exact ⟨adjust_iff.mp h.shrink,index,updated,h.size,result_iff.mp h.result⟩
  · intro h
    have a := result_iff.mpr h.restored
    exact ⟨adjust_iff.mpr h.shrink,ResizeSpan.applied_iff.mpr
      ⟨a.before.snapshot,ResizeSpan.change_iff.mpr ⟨h.index,h.grow⟩⟩,h.size,a⟩

def measure (p : TypedRABOffset.Program) (c : Option Nat)
    (g : TypedArrayInstances.Getter) (n : Nat) : Code Block Unit :=
  .read fun b =>
    let l := (p.shape (extent c)).layout .int8
    let h := TypedArrayFamily.projection l.kind .prototype g.key
    let op := TypedStorage.getter l (.live b.size) g (fun _ _ _ mem => (.typeError,mem))
    (isolate h op).bind fun out => require (out.1 = .normal (number n)) (.done ())

theorem measured {n : Nat} {g : TypedArrayInstances.Getter}
    (ok : Returned ((p.shape (extent c)).layout .int8) (.live b.size) g (number n)) :
    Runs machine (measure p c g n) b () b := by
  refine Runs.read_iff.mpr (Runs.bind_iff.mpr
    ⟨(.normal (number n),TypedArrayFamily.projection .int8 .prototype g.key),b,?_,?_⟩)
  · exact Flow.Linear.isolate_iff.mpr
      ⟨Flow.VM.execution_iff.mp (ok (fun _ _ _ mem => (.typeError,mem))),rfl⟩
  · exact require_iff.mpr ⟨rfl,Runs.done_iff.mpr ⟨rfl,rfl⟩⟩

def check (p : TypedRABOffset.Program) (c : Option Nat) (q : Want) : Code Block Unit :=
  (measure p c .byteOffset q.offset).bind fun _ => measure p c .length q.length

theorem check_run (ok : Cycle p b c q) :
    Runs machine (check p c q) (restore p b) () (restore p b) := by
  refine Runs.bind_iff.mpr ⟨(),restore p b,measured ?_,measured ?_⟩
  · rw [ok.size]; exact ok.result.offset
  · rw [ok.size]; exact ok.result.count

end JsProof.Test262.ResizeOffset

import FlowTypedStaticCustomCall
import FlowTypedArrayVisitsChecks

/-! A short destination is rejected before mutation. A reusable
destination receives the second prefix on the first history without
clearing any untouched suffix. The helper allocates it only once. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedStaticCustomComposition
open TypedStaticCustom
open TypedStaticValues (State Memory Batch)
open Objects.TypedArrays.Static (End)
open Objects.TypedArrays (Element validate)
open Objects.DataViews (History Admits Encoding Update replay zeros)
open TypedArrayStates (target)
open TypedArrayFamily (Family Factory Features Visits)
open TypedStaticStore (request record)
open Flow.Linear (Code machine effect require require_iff)
open DataViewFlow (Trace)
open GeneratorMeta (key)
open TypedArrayFactoryComposition (followed required build build_iff)
open TypedCtorNewComposition (expect expect_iff)
variable {c : Call} {e : Element} {z : End State} {n : Nat} {b : Batch}
  {family : Family} {short le : Bool} {f : Factory} {start stop : History}
  {task : Epoch} {p : TypedStaticCustom.Program}
open TypedStaticValuesComposition (Filled filled_iff)
open TypedArrayIndex (region)

theorem bytes_preserved (ran : Completed c family n false e f le start stop)
    (pick : Encoding) {j : Nat}
    (after : (region (record n e f) le c.input.size).start ≤ j) :
    replay pick stop (record n e f).view.buffer j =
    replay pick start (record n e f).view.buffer j := by
  obtain ⟨z,ys,exec,bytes⟩ := completed_iff.mp ran
  have size := exec.done.2.2
  change c.input.size ≤ n ∧ _ at size
  apply TypedStaticStore.bytesAfter bytes.writes pick
  rw [Nat.zero_add,size.2.2.2]
  exact after

def Contents (task : Epoch) (family : Family) (short : Bool) (e : Element)
    (f : Factory) (le : Bool) :=
  ∃ first, Completed task.first family task.capacity short e f le [] first ∧
    Admits Update.word first ∧
    match task.again with
    | none => short = true
    | some c => short = false ∧ ∃ last,
      Completed c family task.capacity false e f le first last ∧ Admits Update.word last

theorem contents_iff : Contents task family short e f le ↔
    TypedStaticCustom.Contents task family short e f le := by
  unfold Contents TypedStaticCustom.Contents
  refine exists_congr fun first => and_congr completed_iff (and_congr Iff.rfl ?_)
  cases task.again with
  | none => exact Iff.rfl
  | some _ => exact and_congr Iff.rfl (exists_congr fun _ => and_congr completed_iff Iff.rfl)

def setup (f : Factory) (e : Element) (task : Epoch) : Code Unit Unit :=
  (build (request task.capacity) e f).bind fun view =>
    expect (view.length = some task.capacity)

theorem setup_iff : Trace (setup f e task) () () () ↔
    TypedArraySetup.Built (request task.capacity) e f ∧
    (record task.capacity e f).length = some task.capacity := by
  rw [setup,Trace,Flow.VM.execution_iff,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨v,⟨⟩,built,last⟩
    obtain ⟨ok,rfl⟩ := build_iff.mp (Flow.VM.execution_iff.mpr built)
    exact ⟨ok,expect_iff.mp (Flow.VM.execution_iff.mpr last)⟩
  · rintro ⟨ok,sz⟩
    exact ⟨record task.capacity e f,(),Flow.VM.execution_iff.mp (build_iff.mpr ⟨ok,rfl⟩),
      Flow.VM.execution_iff.mp (expect_iff.mpr sz)⟩

def Side (p : TypedStaticCustom.Program) (f : Factory) (e : Element) (task : Epoch) :=
  (∀ le, Filled (record task.capacity e f) le 0
      (List.replicate task.capacity (TypedSpeciesDestination.zero e)) zeros zeros) ∧
  ∀ le, Contents task p.family p.short e f le

theorem reused_iff :
    (Trace (setup f e task) () () () ∧ Side p f e task) ↔
    Reused task p.family p.short e f := by
  rw [setup_iff,Side]
  exact ⟨fun ⟨⟨made,sz⟩,zero,body⟩ => ⟨made,sz,fun le => filled_iff.mp (zero le),
    fun le => contents_iff.mp (body le)⟩,fun ok => ⟨⟨ok.allocated,ok.length⟩,
      fun le => filled_iff.mpr (ok.initial le),fun le => contents_iff.mpr (ok.actions le)⟩⟩

end JsProof.Test262.TypedStaticCustomComposition

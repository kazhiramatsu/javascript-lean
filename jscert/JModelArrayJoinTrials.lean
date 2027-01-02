import JModelArrayJoinCells
import FlowTypedArrayVisits

/-!
Each visit has independent conversion and backing stores. Retain both
orders of byte interpretation, the pre-read, and the successful resize
witness. Every permitted post-state must support the same observation.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.BorrowedJoin
open Objects Test262
open TypedArrays (Element)
open Resizable (Block)
open TypedJoinGrowth (Case)
open TypedJoinGrowthComposition (Resized)
open TypedCtorNewComposition (expect expect_iff)
open TypedResizeComposition (adjust_iff)
open TypedJoinDetach (initial changed)
open TypedJoinDetachComposition (primitive primitive_iff)
open TypedArrayFamily (projection address)
open TypedArrayResize (format)
open DataViewFlow (Trace)
variable {e : Element} {le : Bool} {c : Case} {b : Block}

def Completed (c : Case) (e : Element) (le : Bool) (b : Block) :=
  let a := c.shape.post e le b
  TypedStorage.Indexed a.record le b.data (c.shape.column (format e).big) ∧
  Trace (expect (a.record.length = c.shape.region.length c.shape.target)) () () () ∧
  Joins c e le b

theorem complete_iff (resize : Resized c e b) :
    Completed c e le b ↔ ArrayJoinGrowth.Completed c e le b := by
  unfold Completed ArrayJoinGrowth.Completed
  dsimp only
  exact and_congr TypedStorage.indexed_iff (and_congr expect_iff (joins_iff resize))

def Width (e : Element) :=
  let h := projection e .constructor (.named "BYTES_PER_ELEMENT")
  ∀ fn : Calls Unit, TypedIntrinsic.Read fn h (address .constructor e)
    (GeneratorMeta.key "BYTES_PER_ELEMENT") 1 (.normal (TypedArrayBrands.number e.bytes)) h

theorem width_iff : Width e ↔ TypedGetter.Width e :=
  forall_congr' fun _ => TypedIntrinsic.trace_iff

def eligible (c : Case) (e : Element) :=
  expect (c.shape.maximum ≤ 10 ∧ c.shape.well ∧
    (c.shape.before e).length = some c.shape.size)

structure Trial (c : Case) (e : Element) (le : Bool) : Prop where
  checked : Trace (eligible c e) () () ()
  width : Width e
  aligned : (c.shape.region.view e).offset % e.bytes = 0 ∧
    (c.shape.region.view e).Fits (c.shape.size*e.bytes)
  start : initial.extra = 0
  converted : Trace (primitive c.separator) initial (.normal (.primitive (.text c.separator))) changed
  finish : changed.extra = 1
  resized : ∃ b, Resized c e b
  observed : ∀ b, Resized c e b → Completed c e le b

theorem trial_iff : Trial c e le ↔ ArrayJoinGrowth.Runs c e le := by
  constructor
  · intro ok
    obtain ⟨small,well,size⟩ := expect_iff.mp ok.checked
    obtain ⟨b,resize⟩ := ok.resized
    exact ⟨small,well,width_iff.mp ok.width,ok.aligned,size,ok.start,
      primitive_iff.mp ok.converted,ok.finish,⟨b,adjust_iff.mp resize⟩,fun t step =>
      (complete_iff (adjust_iff.mpr step)).mp (ok.observed t (adjust_iff.mpr step))⟩
  · intro ok
    obtain ⟨b,resize⟩ := ok.changed
    exact ⟨expect_iff.mpr ⟨ok.small,ok.admissible,ok.count⟩,width_iff.mpr ok.width,
      ok.aligned,ok.start,primitive_iff.mpr ok.converted,ok.finish,⟨b,adjust_iff.mpr resize⟩,
      fun t step => (complete_iff step).mpr (ok.precise t (adjust_iff.mp step))⟩

def live (c : Case) := (c.shape.region.length c.shape.target).getD 0

theorem Trial.input (ok : Trial c e le) (step : Resized c e b) :
    Input (c.shape.before e) (c.shape.post e le b) (format e).big (live c) c.shape.size := by
  obtain ⟨read,_,run⟩ := ok.observed b step
  have size := (expect_iff.mp ok.checked).2.1.2.2
  exact ⟨run.1,Nat.le_trans size (by decide),read⟩

theorem Trial.result (ok : Trial c e le) :
    c.expected = ArrayJoin.render c.separator 0 [] (pieces (live c) 0 c.shape.size) := by
  obtain ⟨b,step⟩ := ok.resized
  have run := (ok.observed b step).2.2
  exact (ok.input step).answer run.2.2.1 ((joins_iff step).mp run).2.2.2.2.1

theorem Trial.at_index (ok : Trial c e le) {i : Nat} (hit : i < c.shape.size) :
    ∃ b, Resized c e b ∧
      let w := c.shape.before e
      let a := c.shape.post e le b
      let d := TypedJoinGrowth.cell (format e).big (live c) i
      Captured w a c.separator c.shape.size ∧
      Trace (atKey w a w.id (Assign.indexKey i)) changed (.normal (.primitive d)) changed ∧
      Trace (Flow.JoinSchedule.element (methods w a c.separator) (.primitive d))
        changed (.normal (units (live c) i)) changed := by
  obtain ⟨b,step⟩ := ok.resized
  exact ⟨b,step,(ok.observed b step).2.2.2.2.1,(ok.input step).position hit _⟩

def callback (c : Case) (le : Bool) (e : Element) :=
  (eligible c e).bind fun _ =>
    TypedCtorNewComposition.executeAt (drive c e le c.shape.size) initial (.normal c.expected) changed

theorem callback_iff :
    Trace (callback c le e) () () () ↔
      Trace (eligible c e) () () () ∧
      Trace (drive c e le c.shape.size) initial (.normal c.expected) changed := by
  rw [callback,Trace,Flow.VM.execution_iff,Flow.Runs.bind_iff,Trace,Flow.VM.execution_iff,
    ← TypedCtorNewComposition.executeAt_iff,Trace,Flow.VM.execution_iff]
  exact ⟨fun ⟨⟨⟩,⟨⟩,a,b⟩ => ⟨a,b⟩,fun ⟨a,b⟩ => ⟨(),(),a,b⟩⟩

theorem Trial.executes (ok : Trial c e le) : Trace (callback c le e) () () () := by
  obtain ⟨b,resize⟩ := ok.resized
  exact callback_iff.mpr ⟨ok.checked,(ok.observed b resize).2.2.2.2.2⟩

def Visit (c : Case) (le : Bool) (xs : List Element) :=
  Trace (TypedArrayVisits.visit (callback c le) xs) () xs () ∧
    ∀ e ∈ xs, Trial c e le

theorem visit_iff {xs : List Element} :
    Visit c le xs ↔ TypedArrayFamily.Visits (fun e => ArrayJoinGrowth.Runs c e le) xs := by
  rw [Visit,TypedArrayVisits.visit_iff,TypedArrayFamily.visits_iff]
  exact ⟨fun ⟨_,ok⟩ e j => trial_iff.mp (ok e j),
    fun all => ⟨⟨rfl,fun e j => (trial_iff.mpr (all e j)).executes⟩,
      fun e j => trial_iff.mpr (all e j)⟩⟩

end JsProof.JSCert.Registered.BorrowedJoin

import FlowTypedFillUnits
import FlowTypedArrayFactoryDetach
import Test262TypedArrayIndexSetup

/-!
Construct the concrete buffer, fill it from zero in the specified
byte order and perform a requested host release. The resulting byte
map is computed by the plan. Every relational Prepared witness gives
the same byte at every address, including addresses outside the view.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedFill
open Objects TypedArrays DataViews Flow.Linear
open TypedArrayIndex (Snapshot Filled region converted)
open TypedArrayResize (format)
open DataViewFlow (Trace)
open ByteConversions (Column)
variable {s t u v : Bytes} {w : Witness} {le : Bool} {i : Nat} {col : Column}


open TypedArrayIndex (Sample Prepared)
open TypedArrayFamily (Factory)
open TypedArrayFactoryComposition (build build_iff ifRequested ifRequested_iff followed required)

variable {sample : Sample} {kind : Element} {f : Factory} {mem : Bytes}

def prepare (sample : Sample) (kind : Element) (f : Factory) (le : Bool) : Code Unit Bytes :=
  Flow.Linear.require (sample.shared = true → sample.detached = false ∧ sample.via = false) <|
  (build sample.request kind f).bind fun w =>
    Flow.Linear.require (w.length = some sample.cells.length) <|
    (isolate zeros (fill w le 0 sample.cells)).bind fun done =>
      (ifRequested sample.request kind f sample.detached).bind fun _ => .done done.2

theorem prepare_iff :
    Trace (prepare sample kind f le) () mem () ↔
      (sample.shared = true → sample.detached = false ∧ sample.via = false) ∧
      TypedArraySetup.Built sample.request kind f ∧
      (sample.record kind f).length = some sample.cells.length ∧
      Trace (fill (sample.record kind f) le 0 sample.cells) zeros () mem ∧
      (sample.detached = true → TypedArraySetup.Detached
        (sample.request.layout kind f) (sample.request.capacity kind)) := by
  rw [prepare,required]
  refine and_congr_right fun _ => ?_
  rw [Trace,Flow.VM.execution_iff,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨w,⟨⟩,built,rest⟩
    obtain ⟨allocated,rfl⟩ := build_iff.mp (Flow.VM.execution_iff.mpr built)
    obtain ⟨size,more⟩ := require_iff.mp rest
    obtain ⟨⟨⟨⟩,last⟩,⟨⟩,writes,finish⟩ := Flow.Runs.bind_iff.mp more
    obtain ⟨⟨⟩,⟨⟩,release,done⟩ := Flow.Runs.bind_iff.mp finish
    cases done
    exact ⟨allocated,size,Flow.VM.execution_iff.mpr (isolate_iff.mp writes).1,
      ifRequested_iff.mp (Flow.VM.execution_iff.mpr release)⟩
  · rintro ⟨allocated,size,writes,release⟩
    exact ⟨_,(),Flow.VM.execution_iff.mp (build_iff.mpr ⟨allocated,rfl⟩),
      require_iff.mpr ⟨size,Flow.Runs.bind_iff.mpr ⟨((),mem),(),
        isolate_iff.mpr ⟨Flow.VM.execution_iff.mp writes,rfl⟩,
        Flow.Runs.bind_iff.mpr ⟨(),(),Flow.VM.execution_iff.mp (ifRequested_iff.mpr release),.done⟩⟩⟩⟩

theorem prepared (ran : Trace (prepare sample kind f le) () mem ()) :
    Prepared sample kind f le mem := by
  obtain ⟨isolated,allocated,size,writes,release⟩ := prepare_iff.mp ran
  exact ⟨allocated,size,filled writes,release,isolated⟩

theorem realize (ready : Prepared sample kind f le mem) :
    ∃ v, Trace (prepare sample kind f le) () v () ∧ Same v mem := by
  obtain ⟨v,writes,same⟩ := canonical ready.initialized
  exact ⟨v,prepare_iff.mpr ⟨ready.isolated,ready.allocated,ready.length,writes,ready.host⟩,same⟩

end JsProof.Test262.TypedFill

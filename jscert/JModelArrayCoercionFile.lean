import JModelArrayCoercionScript
import JModelGroupedSource

/-!
The entire conversion script runs from a single fixed heap. Both the
Boolean verifier and the semantic judgment characterize the same trace,
including the installation of methods and the last heap after all catches.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayConversionVM
open Test262
open Test262.ArrayCoercion (Trial Memory initial readPiece grouped)
open Flow.Linear (machine Code)
variable {p : ArrayCoercion.Program} {h t u : Memory} {xs : List Trial}

def main (p : ArrayCoercion.Program) : Code Memory Unit :=
  (enter p.mode).bind fun _ => Flow.Series.compile trial p.tests

def Execution (p : ArrayCoercion.Program) (t : Memory) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (main p) initial)
    (Flow.VM.start (.done ()) t)

theorem stages : Execution p t ↔
    ∃ h, Flow.Runs machine (enter p.mode) initial () h ∧ Trace h p.tests t := by
  rw [Execution,Flow.VM.execution_iff,main,Flow.Runs.bind_iff]
  exact ⟨fun ⟨_,h,init,ran⟩ => ⟨h,init,Flow.VM.execution_iff.mpr ran⟩,
    fun ⟨h,init,ran⟩ => ⟨(),h,init,Flow.VM.execution_iff.mp ran⟩⟩

theorem determined (a : Execution p t) (b : Execution p u) : t = u :=
  congrArg Prod.snd (Option.some.inj ((Flow.Linear.trace_iff.mp a).symm.trans
    (Flow.Linear.trace_iff.mp b)))

def Checked (p : ArrayCoercion.Program) := ∃ t, Execution p t

theorem checked_iff : Checked p ↔ ArrayCoercion.Passed p := by
  constructor
  · rintro ⟨t,ran⟩
    obtain ⟨h,init,steps⟩ := stages.mp ran
    exact ⟨h,t,enter_iff.mp init,sequence_iff.mp steps⟩
  · rintro ⟨h,t,init,steps⟩
    exact ⟨t,stages.mpr ⟨h,enter_iff.mpr init,sequence_iff.mpr steps⟩⟩

theorem completed (ran : Trace h xs t) : ArrayCoercion.run h xs = true := by
  induction xs generalizing h with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨_,step,rest⟩ := cons.mp ran
    rw [ArrayCoercion.run,stepped_iff.mpr step]
    exact ih rest

theorem verify_iff : ArrayCoercion.verify p = true ↔ Checked p := by
  refine ⟨fun verified => checked_iff.mpr (ArrayCoercion.sound verified),?_⟩
  rintro ⟨t,ran⟩
  obtain ⟨_,init,steps⟩ := stages.mp ran
  rw [ArrayCoercion.verify,started_iff.mpr init]
  exact completed steps

theorem file {W Q R : Type} {sys : Flow.System W Q R} {s : W} {src : String} {mode : Bool} :
    ArrayCoercion.Staged.Pass mode src ↔
      Files.groupedSource sys s readPiece grouped mode src Checked := by
  rw [Files.grouped_source_iff]
  exact ⟨fun ⟨h,b,is,q,eq,hdr,spelling,parse,run⟩ =>
      ⟨h,b,is,q,eq,hdr,spelling,parse,checked_iff.mpr run⟩,
    fun ⟨h,b,is,q,eq,hdr,spelling,parse,run⟩ =>
      ⟨h,b,is,q,eq,hdr,spelling,parse,checked_iff.mp run⟩⟩

end JsProof.JSCert.Registered.ArrayConversionVM

import JModelArrayIntrinsicCommands
import JModelGroupedSource

/-!
The VM does not reset the realm after prototype edits or a caught
exception. Any chosen invocation can be inspected in its original
prefix and followed by the remaining commands on its post-heap.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayIntrinsicVM
open Objects Test262
open Test262.ObjectTag (World)
open Test262.ObjectTag.TagFlow (Code)
open Test262.ArrayIntrinsic (boot Command Steps readPiece grouped)
open Flow.Linear (machine)
open Flow (Runs)
variable {p : ArrayIntrinsic.Program} {h t u : World} {x : Command} {xs ys : List Command}

def Trace (h : World) (xs : List Command) (t : World) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (Flow.Series.compile command xs) h)
    (Flow.VM.start (.done ()) t)

theorem cons : Trace h (x::xs) t ↔
    ∃ u, Runs machine (command x) h () u ∧ Trace u xs t :=
  (Flow.VM.execution_iff.trans Flow.Series.cons).trans
    (exists_congr fun _ => and_congr Iff.rfl Flow.VM.execution_iff.symm)

theorem sequence_iff : Trace h xs t ↔ Steps h xs t := by
  induction xs generalizing h with
  | nil =>
    rw [Trace,Flow.VM.execution_iff,Flow.Series.empty]
    exact ⟨fun eq => eq ▸ Steps.stop,fun s => by cases s;rfl⟩
  | cons x rest ih =>
    rw [cons]
    constructor
    · rintro ⟨_,step,more⟩
      exact .more (command_iff.mp step) (ih.mp more)
    · intro steps
      cases steps with
      | more step tail => exact ⟨_,command_iff.mpr step,ih.mpr tail⟩

def main (p : ArrayIntrinsic.Program) : Code Unit :=
  installBindings.bind fun _ => Flow.Series.compile command p.tests

def Execution (p : ArrayIntrinsic.Program) (t : World) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (main p) boot)
    (Flow.VM.start (.done ()) t)

theorem stages : Execution p t ↔
    ∃ h, Runs machine installBindings boot () h ∧ Trace h p.tests t := by
  rw [Execution,Flow.VM.execution_iff,main,Flow.Runs.bind_iff]
  exact ⟨fun ⟨_,h,init,ran⟩ => ⟨h,init,Flow.VM.execution_iff.mpr ran⟩,
    fun ⟨h,init,ran⟩ => ⟨(),h,init,Flow.VM.execution_iff.mp ran⟩⟩

theorem unique (a : Execution p t) (b : Execution p u) : t = u :=
  congrArg Prod.snd (Option.some.inj ((Flow.Linear.trace_iff.mp a).symm.trans
    (Flow.Linear.trace_iff.mp b)))

theorem position (ok : Execution p t) (selected : p.tests = xs ++ x :: ys) :
    ∃ init before after, Runs machine installBindings boot () init ∧
      Trace init xs before ∧ Runs machine (command x) before () after ∧ Trace after ys t := by
  obtain ⟨init,entry,ran⟩ := stages.mp ok
  rw [selected] at ran
  obtain ⟨before,pre,rest⟩ := Flow.Series.trace_append.mp ran
  obtain ⟨after,step,tail⟩ := cons.mp rest
  exact ⟨init,before,after,entry,pre,step,tail⟩

theorem managed_failure (ok : Execution p t)
    (selected : p.tests = xs ++ .invoke .managed (.throws false) :: ys) :
    ∃ init before i after, Runs machine installBindings boot () init ∧
      Trace init xs before ∧ Runs machine resolve before () before ∧
      ObjectTag.lookup before "proxy" = some (.object i) ∧ Incident before i after ∧
      after.extra.invalid = false ∧ Trace after ys t := by
  obtain ⟨init,before,after,entry,pre,step,tail⟩ := position ok selected
  obtain ⟨read,i,_,arg,proof,valid⟩ := failure step
  obtain ⟨_,seen,rfl⟩ := managed.mp arg
  exact ⟨init,before,i,after,entry,pre,read,seen,proof,valid,tail⟩

def Checked (p : ArrayIntrinsic.Program) := ∃ t, Execution p t

theorem checked_iff : Checked p ↔ ArrayIntrinsic.Passed p := by
  constructor
  · rintro ⟨t,ran⟩
    obtain ⟨h,init,steps⟩ := stages.mp ran
    exact ⟨h,t,initialized.mp init,sequence_iff.mp steps⟩
  · rintro ⟨h,t,init,steps⟩
    exact ⟨t,stages.mpr ⟨h,initialized.mpr init,sequence_iff.mpr steps⟩⟩

theorem file {W Q R : Type} {sys : Flow.System W Q R} {s : W} {src : String} {mode : Bool} :
    ArrayIntrinsic.Staged.Pass mode src ↔
      Files.groupedSource sys s readPiece grouped mode src Checked := by
  rw [Files.grouped_source_iff]
  exact ⟨fun ⟨h,b,is,q,eq,hdr,spelling,parse,run⟩ =>
      ⟨h,b,is,q,eq,hdr,spelling,parse,checked_iff.mpr run⟩,
    fun ⟨h,b,is,q,eq,hdr,spelling,parse,run⟩ =>
      ⟨h,b,is,q,eq,hdr,spelling,parse,checked_iff.mp run⟩⟩

end JsProof.JSCert.Registered.ArrayIntrinsicVM

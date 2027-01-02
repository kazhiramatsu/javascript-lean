import JModelArraySignedWitness
import JModelGroupedSource

/-!
One VM execution from the initial heap. The work guard is recovered
as a separate condition on the parsed trials when characterizing
executable verification. Source replay retains the full semantic domain.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.SignedLengthVM
open Objects Test262
open Test262.ArrayCoercion (Memory initial)
open Test262.ArraySigned (Trial Steps readPiece grouped enabled)
open Flow.Linear (machine Code)
open Flow (Runs)
variable {p : ArraySigned.Program} {h t u : Memory} {x : Trial} {xs ys : List Trial}

def Trace (h : Memory) (xs : List Trial) (t : Memory) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (Flow.Series.compile trial xs) h)
    (Flow.VM.start (.done ()) t)

theorem cons : Trace h (x::xs) t ↔
    ∃ u, Runs machine (trial x) h () u ∧ Trace u xs t :=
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
      exact .more (step_iff.mp step) (ih.mp more)
    · intro steps
      cases steps with
      | more step tail => exact ⟨_,step_iff.mpr step,ih.mpr tail⟩

theorem run_iff : ArraySigned.run h xs = true ↔
    xs.all enabled = true ∧ ∃ t, Trace h xs t := by
  induction xs generalizing h with
  | nil => exact ⟨fun _ => ⟨rfl,h,sequence_iff.mpr .stop⟩,fun _ => rfl⟩
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true]
    constructor
    · intro ok
      rw [ArraySigned.run] at ok
      cases got : ArraySigned.step h x with
      | none => rw [got] at ok; cases ok
      | some u =>
        rw [got] at ok
        obtain ⟨okHead,step⟩ := executable.mp got
        obtain ⟨okTail,t,tail⟩ := ih.mp ok
        exact ⟨⟨okHead,okTail⟩,t,cons.mpr ⟨u,step,tail⟩⟩
    · rintro ⟨⟨okHead,okTail⟩,t,ran⟩
      obtain ⟨u,step,tail⟩ := cons.mp ran
      exact ArraySigned.Staged.more h u x xs (executable.mpr ⟨okHead,step⟩)
        (ih.mpr ⟨okTail,t,tail⟩)

def main (p : ArraySigned.Program) : Code Memory Unit :=
  (begin p.mode).bind fun _ => Flow.Series.compile trial p.tests

def Execution (p : ArraySigned.Program) (t : Memory) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (main p) initial)
    (Flow.VM.start (.done ()) t)

theorem stages : Execution p t ↔
    ∃ h, Runs machine (begin p.mode) initial () h ∧ Trace h p.tests t := by
  rw [Execution,Flow.VM.execution_iff,main,Flow.Runs.bind_iff]
  exact ⟨fun ⟨_,h,init,ran⟩ => ⟨h,init,Flow.VM.execution_iff.mpr ran⟩,
    fun ⟨h,init,ran⟩ => ⟨(),h,init,Flow.VM.execution_iff.mp ran⟩⟩

theorem at_trial (ok : Execution p t) (selected : p.tests = xs ++ x :: ys) :
    ∃ start before after, Runs machine (begin p.mode) initial () start ∧
      start.node ArraySigned.proto = some parent ∧
      Trace start xs before ∧ Runs machine (trial x) before () after ∧ Trace after ys t := by
  obtain ⟨start,entry,ran⟩ := stages.mp ok
  rw [selected] at ran
  obtain ⟨before,pre,rest⟩ := Flow.Series.trace_append.mp ran
  obtain ⟨after,step,tail⟩ := cons.mp rest
  exact ⟨start,before,after,entry,parent_present entry,pre,step,tail⟩

def Checked (p : ArraySigned.Program) := ∃ t, Execution p t

theorem checked_iff : Checked p ↔ ArraySigned.Passed p := by
  constructor
  · rintro ⟨t,ran⟩
    obtain ⟨h,init,steps⟩ := stages.mp ran
    exact ⟨h,t,begin_iff.mp init,sequence_iff.mp steps⟩
  · rintro ⟨h,t,init,steps⟩
    exact ⟨t,stages.mpr ⟨h,begin_iff.mpr init,sequence_iff.mpr steps⟩⟩

theorem verify_iff : ArraySigned.verify p = true ↔ p.tests.all enabled = true ∧ Checked p := by
  constructor
  · intro ok
    rw [ArraySigned.verify] at ok
    cases start : ArraySigned.start p.mode with
    | none => rw [start] at ok; cases ok
    | some h =>
      rw [start] at ok
      obtain ⟨safe,t,ran⟩ := run_iff.mp ok
      exact ⟨safe,t,stages.mpr ⟨h,start_iff.mp start,ran⟩⟩
  · rintro ⟨safe,t,ran⟩
    obtain ⟨h,start,steps⟩ := stages.mp ran
    exact ArraySigned.Staged.complete p h (start_iff.mpr start) (run_iff.mpr ⟨safe,t,steps⟩)

theorem file {W Q R : Type} {sys : Flow.System W Q R} {s : W} {src : String} {mode : Bool} :
    ArraySigned.Staged.Pass mode src ↔
      Files.groupedSource sys s readPiece grouped mode src Checked := by
  rw [Files.grouped_source_iff]
  exact ⟨fun ⟨h,b,is,q,eq,hdr,spelling,parse,run⟩ =>
      ⟨h,b,is,q,eq,hdr,spelling,parse,checked_iff.mpr run⟩,
    fun ⟨h,b,is,q,eq,hdr,spelling,parse,run⟩ =>
      ⟨h,b,is,q,eq,hdr,spelling,parse,checked_iff.mp run⟩⟩

end JsProof.JSCert.Registered.SignedLengthVM

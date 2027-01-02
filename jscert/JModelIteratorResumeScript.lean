import JModelCommandProfiles
import Test262IteratorResume

/-! A relational launch supplies the heap and the outer iterator.
For checked scripts we also recover the exact executable launch. No converse
completeness assumption about the launch checker is required. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorResumeScript
open Test262 Commands
open IteratorResume
variable {h z : IteratorResume.State} {xs : List Observation} {strict : Bool} {src : String}

theorem single : Implements IteratorResume.run (fun s x t => IteratorResume.Step s t x) :=
  step_iff

theorem sequence_iff : Steps h xs z ↔ Trace IteratorResume.run h xs z := by
  apply from_steps single
  · intro a b
    constructor
    · intro ok; cases ok; rfl
    · rintro rfl; exact .done
  · intro a l rest b
    constructor
    · intro ok
      cases ok with
      | more hit tail => exact ⟨_,hit,tail⟩
    · rintro ⟨_,hit,tail⟩; exact .more hit tail

theorem frame {q} (hit : IteratorResume.run h q = some z) : z.outer = h.outer := by
  have step := step_iff.mp hit
  cases q with
  | check =>
    obtain ⟨_,_,_,_,rfl⟩ := step
    rfl
  | same =>
    obtain ⟨_,rfl⟩ := step
    rfl

theorem at_check {xs ys q}
    (trace : Trace IteratorResume.run h (xs ++ .check q :: ys) z) :
    ∃ s out, Trace IteratorResume.run h xs s ∧ helperMatches s.heap q.request = true ∧
      Objects.Iteration.Helper.Resumed (machine s.outer) s.heap q.request out ∧
      Observes out q.expect ∧ Trace IteratorResume.run {s with heap := out.2} ys z := by
  obtain ⟨s,t,before,hit,after⟩ := at_call.mp trace
  obtain ⟨enabled,out,resumed,expected,rfl⟩ := call_iff.mp hit
  exact ⟨s,out,before,enabled,resumed,expected,after⟩

def Script (strict : Bool) (src : String) :=
  ∃ s, File lexAll parse (fun _ => some s) IteratorResume.Program.operations IteratorResume.run
    (fun p => Prepared p.setup s) strict src

theorem file : IteratorResume.Pass strict src ↔ Script strict src := by
  constructor
  · rintro ⟨ts,p,read,parsed,s,t,setup,ran⟩
    exact ⟨s,file_iff.mpr ⟨ts,p,read,parsed,setup,s,t,rfl,sequence_iff.mp ran⟩⟩
  · rintro ⟨s,chain⟩
    obtain ⟨ts,p,read,parsed,began,w,t,init,path⟩ := file_iff.mp chain
    cases init
    exact ⟨ts,p,read,parsed,_,t,began,sequence_iff.mpr path⟩

def Checked := SetupFile lexAll parse (fun p => prepare p.setup)
  IteratorResume.Program.operations IteratorResume.run IteratorResume.State.outer

theorem checked {ts p} (lexed : LexedWith lexAll strict src ts)
    (parsed : parse ts = some p) (ok : p.both = true) : Checked strict src := by
  apply (setup_file (lexer := lexAll) (parser := parse) (mode := strict)
    (init := fun q : IteratorResume.Program => prepare q.setup)
    (items := IteratorResume.Program.operations) (step := IteratorResume.run)
    (rel := Steps) (view := IteratorResume.State.outer) frame sequence_iff).mp
  cases result : p.run with
  | none => rw [IteratorResume.Program.both,result] at ok; cases ok
  | some z =>
    obtain ⟨s,start,ran⟩ := GeneratorMeta.unpack result
    exact ⟨ts,p,z,lexed,parsed,s,start,steps_iff.mp ran⟩

end JsProof.JSCert.Registered.IteratorResumeScript

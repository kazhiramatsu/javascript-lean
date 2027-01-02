import JModelAtomicPauseSignal
import FlowConstructorCheckFile
import JModelPipeline

/-!
Use the same property lookup and new-expression plans as the constructor
profile. Calls can signal the host. Construction raises TypeError while
preserving the allocation cursor and never enters the hint plan.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AtomicPauseFile
open Test262 Test262.AtomicPause
open Flow.Linear (machine)
variable {W Q R : Type} (sys : Flow.System W Q R) (s : W)
    {strict : Bool} {src : String} {p : AtomicPause.Program} {n : Nat}
    {profile : AtomicPause.Profile}

def Selected :=
  ∀ n, ConstructorCheck.Trace
    (ConstructorCheck.select (library "Atomics") memberPath.names) n entry n

theorem selected_iff : Selected ↔ Constructors.Binds (library "Atomics") memberPath.names entry := by
  constructor
  · intro all
    have atZero := all 0
    rw [ConstructorCheck.Trace,Flow.VM.execution_iff,ConstructorCheck.select_iff] at atZero
    exact atZero.1
  · intro bound n
    rw [ConstructorCheck.Trace,Flow.VM.execution_iff,ConstructorCheck.select_iff]
    exact ⟨bound,rfl⟩

def Evidence (p : AtomicPause.Program) (n : Nat) :=
  (p.profile = .call ∧ n = 1 ∧ Selected ∧
    ∀ (S H : Type) (f : Option (H → H)) (w : World S H),
      ∃ t, Flow.Runs machine (AtomicPauseSignal.compare f) w () t) ∨
  (p.profile = .constructor ∧ n = 2 ∧ ConstructorCheck.File library (statements p.message) ∧
    ∀ now beginAt, ConstructorCheck.Trace
      (ConstructorCheck.construct (library "Atomics") now attempt) beginAt .typeError beginAt)

theorem evidence_iff : Evidence p n ↔ AtomicPause.Runs strict p n := by
  constructor
  · rintro (⟨mode,rfl,selected,paused⟩ | ⟨mode,rfl,checks,rejected⟩)
    · refine .call mode (selected_iff.mp selected) ?_
      intro S H f w
      obtain ⟨t,run⟩ := paused S H f w
      obtain ⟨result,done⟩ := AtomicPauseSignal.compare_iff.mp run
      exact ⟨result,t,done⟩
    · exact .reject mode (ConstructorCheck.file_iff.mp checks) (fun now beginAt =>
        ConstructorCheck.construct_trace.mp (rejected now beginAt))
  · intro h
    cases h with
    | call mode bound paused =>
      refine .inl ⟨mode,rfl,selected_iff.mpr bound,?_⟩
      intro S H f w
      obtain ⟨result,t,done⟩ := paused S H f w
      exact ⟨t,AtomicPauseSignal.compare_iff.mpr ⟨result,done⟩⟩
    | reject mode checks rejected =>
      exact .inr ⟨mode,rfl,ConstructorCheck.file_iff.mpr checks,fun now beginAt =>
        ConstructorCheck.construct_trace.mpr (rejected now beginAt)⟩

theorem file : AtomicPause.PassAs profile strict src ↔
    Accepted sys s AtomicPause.lex AtomicPause.parse strict src
      (fun p => p.profile = profile ∧ ∃ n, Evidence p n) := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,b,k,h,r,m,done⟩ => ⟨ts,b,h,r,m,k,evidence_iff.mpr done⟩,
    fun ⟨ts,b,h,r,m,k,done⟩ => ⟨ts,b,k,h,r,m,evidence_iff.mp done⟩⟩

end JsProof.JSCert.Registered.AtomicPauseFile

import JModelComputedKeys
import JModelPipeline

/-!
Writes and probes form a single closed plan. Any allowed name selection
produces exactly the final object at its terminal VM state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ComputedNumericFile
open Test262 Test262.ComputedNumeric
open Flow.Linear (Code machine expansion)
open ComputedKeys (put inspect writes reads alternative)
variable {W Q R : Type} (sys : Flow.System W Q R) (s : W)
    {caller : Bool} {src : String} {p : ComputedNumeric.Program} {o : Objects.Object}

def program (p : ComputedNumeric.Program) : Code Objects.Object Unit :=
  (Flow.Series.compile put p.entries).bind fun _ => Flow.Series.compile inspect p.probes

def Executed (p : ComputedNumeric.Program) (o : Objects.Object) : Prop :=
  Flow.VM.Trace expansion (Flow.VM.start (program p) {}) (Flow.VM.start (.done ()) o)

theorem executed_iff : Executed p o ↔
    Installed {} p.entries o ∧ ∀ a ∈ p.probes, Observed o a := by
  rw [Executed,Flow.VM.execution_iff,program,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨_,mid,first,last⟩
    obtain ⟨all,rfl⟩ := reads.mp last
    exact ⟨writes.mp first,all⟩
  · rintro ⟨start,all⟩
    exact ⟨(),o,writes.mpr start,reads.mpr ⟨all,rfl⟩⟩

theorem stable (h : Executed p o) :
    (∀ t, MayInstall {} p.entries t ↔ t = o) ∧
      ∀ a ∈ p.probes, (∃ k, a.name.Allowed k) ∧
        ∀ k, a.name.Allowed k → o.own (.string k) = some (data a.expected) := by
  obtain ⟨start,all⟩ := executed_iff.mp h
  refine ⟨start.all,?_⟩
  intro a mem
  obtain ⟨k,_,unique,_⟩ := all a mem
  exact ⟨⟨k,(unique k).mpr rfl⟩,fun _ allowed => (all a mem).independent allowed⟩

theorem file : ComputedNumeric.Pass caller src ↔
    Accepted sys s ComputedNumeric.lex ComputedNumeric.parse caller src
      (fun p => ∃ o, Executed p o) := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,b,h,k,w,done⟩ => ⟨ts,b,h,k,w,executed_iff.mpr done⟩,
    fun ⟨ts,b,h,k,w,done⟩ => ⟨ts,b,h,k,w,executed_iff.mp done⟩⟩

end JsProof.JSCert.Registered.ComputedNumericFile

import JModelArraySpeciesFinish
import JModelPipeline

/-! The cut parser and strictness follow the registration. Each file
produces a single trace from the seed realm to the store after the
helper. Either mode verifies the same post-store and result object. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.SpeciesPropertyVM
open Objects Test262
open Flow (Runs)
open Flow.Linear (machine effect fetch sequence)
open Test262.SpeciesProperties (Constructor Property Store Realm State V Installed)
open Test262.SpeciesScripts.SpeciesFlow (Code ResultCode)

variable {W Q R : Type} {sys : Flow.System W Q R} {s : W} {src : String} {strict : Bool}
  {p : SpeciesProperties.Program} {q : SpeciesEditProperties.Program}

def CallbackCase (strict : Bool) (p : SpeciesProperties.Program) :=
  SpeciesProperties.valid p = true ∧ ∃ t, Checked (call p) strict p.result p.expected t

def EditCase (strict : Bool) (p : SpeciesEditProperties.Program) :=
  SpeciesEditProperties.valid p = true ∧ ∃ t, Checked (edit p) strict p.result p.expected t

theorem callback_check : CallbackCase strict p ↔ SpeciesProperties.check p = true := by
  rw [SpeciesProperties.check_iff]
  constructor
  · rintro ⟨valid,t,proof⟩
    obtain ⟨h,pre,probe⟩ := stages.mp proof
    exact ⟨valid,t,h,call_iff.mp pre,observed.mp probe⟩
  · rintro ⟨valid,t,h,pre,probe⟩
    exact ⟨valid,t,stages.mpr ⟨h,call_iff.mpr pre,observed.mpr probe⟩⟩

theorem edit_check : EditCase strict q ↔ SpeciesEditProperties.check q = true := by
  rw [SpeciesEditProperties.check_iff]
  constructor
  · rintro ⟨valid,t,proof⟩
    obtain ⟨h,pre,probe⟩ := stages.mp proof
    exact ⟨valid,t,h,edit_iff.mp pre,observed.mp probe⟩
  · rintro ⟨valid,t,h,pre,probe⟩
    exact ⟨valid,t,stages.mpr ⟨h,edit_iff.mpr pre,observed.mpr probe⟩⟩

theorem callback_file : SpeciesProperties.Pass strict src ↔
    ∃ a b, Accepted sys s (AccessorScan.lexCut a b) SpeciesProperties.parse
      strict src (CallbackCase strict) := by
  constructor
  · rintro ⟨a,b,ts,p,h,t,lex,parsed,valid,pre,probe⟩
    exact ⟨a,b,accepted_iff.mpr ⟨ts,p,lex,parsed,valid,t,
      stages.mpr ⟨h,call_iff.mpr pre,probe_iff.mpr probe⟩⟩⟩
  · rintro ⟨a,b,ok⟩
    obtain ⟨ts,p,lex,parsed,valid,t,proof⟩ := accepted_iff.mp ok
    obtain ⟨h,pre,probe⟩ := stages.mp proof
    exact ⟨a,b,ts,p,h,t,lex,parsed,valid,call_iff.mp pre,probe_iff.mp probe⟩

theorem edit_file : SpeciesEditProperties.Pass strict src ↔
    ∃ a b, Accepted sys s (AccessorScan.lexCut a b) SpeciesEditProperties.parse
      strict src (EditCase strict) := by
  constructor
  · rintro ⟨a,b,ts,p,h,t,lex,parsed,valid,pre,probe⟩
    exact ⟨a,b,accepted_iff.mpr ⟨ts,p,lex,parsed,valid,t,
      stages.mpr ⟨h,edit_iff.mpr pre,probe_iff.mpr probe⟩⟩⟩
  · rintro ⟨a,b,ok⟩
    obtain ⟨ts,p,lex,parsed,valid,t,proof⟩ := accepted_iff.mp ok
    obtain ⟨h,pre,probe⟩ := stages.mp proof
    exact ⟨a,b,ts,p,h,t,lex,parsed,valid,edit_iff.mp pre,probe_iff.mp probe⟩

end JsProof.JSCert.Registered.SpeciesPropertyVM

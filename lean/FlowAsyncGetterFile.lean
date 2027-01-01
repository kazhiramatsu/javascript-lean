import FlowAsyncGetterMachine

/-!
Both Script modes bind the exact input. The passing VM and the getter
evidence identify the same thrown object, message and promise history.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncGetterComposition
open AsyncGeneratorGetter
open PromiseMethod (World Job)
open Flow.Linear (Code effect machine expansion fetch insist isolate)
open Flow (Runs)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p jobs t, LexedWith AsyncGeneratorGetter.lexAll strict effective ts ∧
    AsyncGeneratorGetter.parse ts = some p ∧ Trace p jobs t

variable {p : Script} {strict : Bool} {effective : String}

theorem passes_iff : (∃ jobs t, Trace p jobs t) ↔ p.Passes := by
  constructor
  · rintro ⟨jobs,t,run⟩
    obtain ⟨first,status⟩ := accepted_iff.mp run
    exact ⟨jobs,t,returned_iff.mp first,status⟩
  · rintro ⟨jobs,t,run,status⟩
    exact ⟨jobs,t,accepted_iff.mpr ⟨returned_iff.mpr run,status⟩⟩

theorem expects :
    (∃ jobs t, Trace p jobs t) ↔ p.source.message = p.message ∧ p.position.ExpectedResult :=
  passes_iff.trans p.iff

theorem pass_iff : Pass strict effective ↔ AsyncGeneratorGetter.Pass strict effective := by
  constructor
  · rintro ⟨ts,prog,jobs,t,lex,parsed,run⟩
    exact ⟨ts,prog,lex,parsed,passes_iff.mp ⟨jobs,t,run⟩⟩
  · rintro ⟨ts,prog,lex,parsed,ok⟩
    obtain ⟨jobs,t,run⟩ := passes_iff.mpr ok
    exact ⟨ts,prog,jobs,t,lex,parsed,run⟩

theorem pass {header body source : String} {ts : AsyncGeneratorGetter.Tokens} {p : Script}
    (bind : source = header ++ body) (comment : headerOK header = true)
    (tokens : AsyncGeneratorGetter.lexAll body = .ok ts)
    (read : AsyncGeneratorGetter.parse ts = some p) (ok : p.check = true) (strict : Bool) :
    Pass strict (script strict source) :=
  pass_iff.mpr (AsyncGeneratorGetter.pass bind comment tokens read ok strict)

theorem Pass.evidence (ok : Pass strict effective) :
    ∃ ts p jobs t, LexedWith AsyncGeneratorGetter.lexAll strict effective ts ∧
      AsyncGeneratorGetter.parse ts = some p ∧ Trace p jobs t ∧ Evidence p jobs t := by
  obtain ⟨ts,prog,jobs,t,lex,parsed,run⟩ := ok
  exact ⟨ts,prog,jobs,t,lex,parsed,run,trace_iff.mp run⟩

end JsProof.Test262.AsyncGetterComposition

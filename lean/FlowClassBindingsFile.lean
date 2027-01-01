import FlowClassBindingsChecked

/-! A two-way bridge to the existing semantic judgment. Certificates
    generated from Program.check also establish CheckedPass, which rules out
    structural comparisons of closure and parent projections. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ClassBindings.BindingFlow
open Values Objects
open Flow (Runs)
open Flow.Effect (Implements)

def Success (p : Program) : Prop := p.valid = true ∧ ∃ out t, Execution p out t

def CheckedSuccess (p : Program) : Prop :=
  p.valid = true ∧ ∃ out t, Execution p out t ∧ Supported out

theorem success_iff {p : Program} : Success p ↔ p.Success := by
  constructor
  · rintro ⟨valid,_,_,ran⟩
    exact ⟨valid,_,execution_iff.mp ⟨_,ran⟩⟩
  · rintro ⟨valid,out,ok⟩
    exact ⟨valid,out,execution_iff.mpr ok⟩

theorem checked_success {p : Program} (ok : p.check = true) : CheckedSuccess p := by
  rw [Program.check,Bool.and_eq_true] at ok
  refine ⟨ok.1,?_⟩
  cases done : p.execute with
  | none => rw [done] at ok; cases ok.2
  | some out => exact ⟨out,checked_output done⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Success p

def CheckedPass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ CheckedSuccess p

theorem pass_iff {strict effective} :
    Pass strict effective ↔ ClassBindings.Pass strict effective := by
  constructor
  · rintro ⟨_,_,lex,parsed,ok⟩
    exact ⟨_,_,lex,parsed,success_iff.mp ok⟩
  · rintro ⟨_,_,lex,parsed,ok⟩
    exact ⟨_,_,lex,parsed,success_iff.mpr ok⟩

theorem CheckedPass.pass {strict effective} (ok : CheckedPass strict effective) :
    Pass strict effective := by
  obtain ⟨_,_,lex,parsed,valid,_,_,trace,_⟩ := ok
  exact ⟨_,_,lex,parsed,valid,_,_,trace⟩

theorem checked_pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (read : parse ts = some p)
    (ok : p.check = true) (strict : Bool) :
    CheckedPass strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment tokens strict,read,checked_success ok⟩

end JsProof.Test262.ClassBindings.BindingFlow

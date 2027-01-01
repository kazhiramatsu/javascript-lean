import FlowClassGrammarReflect
import Test262ClassSpecial

/-! Method bodies are never invoked in this profile. Install the
    declaration, project away executable code tables, then replay the
    assertions on the projected world. All object identities are kept. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ClassSpecial.SpecialFlow
open Objects Classes Classes.ClassFlow
open Flow (Runs)

def declaration (d : Definition) : ProgramStep Unit :=
  (GrammarFlow.install d.decl).bind fun _ =>
  .read fun projected => .write (forget projected) (.done ())

theorem declaration_iff {d h} :
    Runs machine (declaration d) Classes.empty () h ↔ d.run = some h := by
  rw [declaration,Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,w,build,rest⟩
    rw [Runs.read_iff,Runs.write_iff] at rest
    cases rest
    obtain ⟨u,made,_⟩ := allocated d
    obtain ⟨v,installed,rfl⟩ := evaluated made
    have eq := build.deterministic (GrammarFlow.install_iff.mpr installed)
    cases eq.2
    exact made
  · intro made
    obtain ⟨v,installed,rfl⟩ := evaluated made
    exact ⟨(),v,GrammarFlow.install_iff.mpr installed,.read (.write .done)⟩

def compile (p : Program) : ProgramStep (List Grammar.Observation) :=
  (declaration p.definition).bind fun _ => GrammarFlow.sequence p.assertions

def Executed (p : Program) (log : List Grammar.Observation) (t : Store) : Prop :=
  Flow.VM.Trace expand (Flow.VM.start (compile p) Classes.empty) (Flow.VM.start (.done log) t)

theorem executed_iff {p log t} : Executed p log t ↔ p.run = some (log,t) := by
  rw [Executed,Flow.VM.execution_iff,compile,Runs.bind_iff,Program.run]
  constructor
  · rintro ⟨⟨⟩,h,made,observed⟩
    rw [declaration_iff.mp made]
    exact GrammarFlow.checks_iff.mpr (GrammarFlow.sequence_iff.mp observed)
  · intro run
    obtain ⟨h,made,checks⟩ := Grammar.splitBind run
    exact ⟨(),h,declaration_iff.mpr made,GrammarFlow.sequence_iff.mpr
      (GrammarFlow.checks_iff.mp checks)⟩

theorem projected {p log t} (ok : Executed p log t) :
    ∃ w, Grammar.Evaluated Classes.empty p.definition.decl w ∧
      Shape p.definition.site (forget w) ∧ Grammar.Checked (forget w) p.assertions log t := by
  obtain ⟨h,made,checks⟩ := Grammar.splitBind (executed_iff.mp ok)
  obtain ⟨w,decl,rfl⟩ := evaluated made
  exact ⟨w,decl,shape made,Grammar.checked checks⟩

def Success (helpers : Bool) (p : Program) : Prop :=
  p.base.valid helpers = true ∧ ∃ log t, Executed p log t

theorem success_iff {helpers p} : Success helpers p ↔ Passed helpers p := by
  constructor
  · rintro ⟨valid,log,t,ok⟩
    obtain ⟨h,made,checks⟩ := Grammar.splitBind (executed_iff.mp ok)
    obtain ⟨w,decl,rfl⟩ := evaluated made
    exact ⟨valid,valid_declaration _,_,log,t,w,made,shape made,decl,rfl,checks,Grammar.checked checks⟩
  · rintro ⟨valid,_,h,log,t,_,made,_,_,_,checks,_⟩
    refine ⟨valid,log,t,executed_iff.mpr ?_⟩
    rw [Program.run,made]
    exact checks

def Pass (helpers strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Success helpers p

theorem pass_iff {helpers strict effective} :
    Pass helpers strict effective ↔ ClassSpecial.Pass helpers strict effective := by
  constructor
  · rintro ⟨ts,p,lex,read,ok⟩
    exact ⟨ts,p,lex,read,success_iff.mp ok⟩
  · rintro ⟨ts,p,lex,read,ok⟩
    exact ⟨ts,p,lex,read,success_iff.mpr ok⟩

end JsProof.Test262.ClassSpecial.SpecialFlow

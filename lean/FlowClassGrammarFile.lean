import FlowClassGrammarObserve
import Test262ClassGrammar

/-!
Even a file with zero assertions installs every class in source order.
The helper flag is a static input. All dynamic checks, including the
link checks, share one execution starting from the empty store.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.GrammarFlow
open Values Objects ClassFlow Grammar
open Flow (Runs)
open Flow.Effect (Implements)

variable {p : Grammar.Program} {helper : Bool} {h t u : Store}
  {log other : List Grammar.Observation}

def prepare (p : Grammar.Program) : ProgramStep Unit :=
  (load p.classes).bind fun _ => inspect p.classes

theorem prepare_iff :
    Runs machine (prepare p) Classes.empty () h ↔ Loaded Classes.empty p.classes h ∧
      ∀ d, d ∈ p.classes → d.Bound h := by
  rw [prepare,Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,_,built,links⟩
    obtain ⟨all,rfl⟩ := inspect_iff.mp links
    exact ⟨load_iff.mp built,all⟩
  · rintro ⟨built,all⟩
    exact ⟨(),_,load_iff.mpr built,inspect_iff.mpr ⟨all,rfl⟩⟩

def program (p : Grammar.Program) : ProgramStep (List Grammar.Observation) :=
  (prepare p).bind fun _ => sequence p.assertions

def Execution (p : Grammar.Program) (log : List Grammar.Observation) (t : Store) : Prop :=
  Flow.VM.Trace expand (Flow.VM.start (program p) Classes.empty) (Flow.VM.start (.done log) t)

theorem execution_iff : Execution p log t ↔ ∃ h,
    Loaded Classes.empty p.classes h ∧ (∀ d, d ∈ p.classes → d.Bound h) ∧
      Checked h p.assertions log t := by
  rw [Execution,Flow.VM.execution_iff,program,Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,_,init,rest⟩
    obtain ⟨built,all⟩ := prepare_iff.mp init
    exact ⟨_,built,all,sequence_iff.mp rest⟩
  · rintro ⟨_,built,all,rest⟩
    exact ⟨(),_,prepare_iff.mpr ⟨built,all⟩,sequence_iff.mpr rest⟩

theorem unique (a : Execution p log t) (b : Execution p other u) :
    log = other ∧ t = u :=
  (Flow.VM.execution_iff.mp a).deterministic (Flow.VM.execution_iff.mp b)

theorem count (run : Execution p log t) : log.length = p.assertions.length := by
  obtain ⟨_,_,_,ok⟩ := execution_iff.mp run
  exact ok.count

def Success (p : Grammar.Program) (helper : Bool) : Prop :=
  p.valid helper = true ∧ p.classes ≠ [] ∧ ∃ log t, Execution p log t

theorem success_iff : Success p helper ↔ p.Success helper := by
  constructor
  · rintro ⟨valid,nonempty,events,final,run⟩
    obtain ⟨mid,built,all,checked⟩ := execution_iff.mp run
    exact ⟨valid,nonempty,mid,events,final,built,all,checked⟩
  · rintro ⟨valid,nonempty,_,_,_,built,all,checked⟩
    exact ⟨valid,nonempty,_,_,execution_iff.mpr ⟨_,built,all,checked⟩⟩

theorem first (ok : Success p helper) :
    ∃ d ds h, p.classes = d :: ds ∧
      Flow.VM.Trace expand (Flow.VM.start (install d) Classes.empty)
        (Flow.VM.start (.done ()) h) ∧ d.Bound h ∧ d.Fresh Classes.empty h := by
  obtain ⟨d,ds,h,head,ran,info⟩ := (success_iff.mp ok).first
  exact ⟨d,ds,h,head,Flow.VM.execution_iff.mpr (install_iff.mpr ran),info⟩

def Pass (helper strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith Grammar.lexAll strict effective ts ∧
    Grammar.parse ts = some p ∧ Success p helper

theorem pass_iff {strict effective} :
    Pass helper strict effective ↔ Grammar.Pass helper strict effective := by
  constructor
  · rintro ⟨_,_,lex,parsed,ok⟩
    exact ⟨_,_,lex,parsed,success_iff.mp ok⟩
  · rintro ⟨_,_,lex,parsed,ok⟩
    exact ⟨_,_,lex,parsed,success_iff.mpr ok⟩

end JsProof.Test262.Classes.GrammarFlow

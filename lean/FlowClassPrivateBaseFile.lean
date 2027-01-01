import FlowClassPrivateBaseCommand
import Test262ClassPrivateBase
import FlowRun

/-! Whole-script equivalence for private read and write failures.
    The final heap is the one after all harness exception allocations. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ClassPrivateBase.BaseFlow
open Values Objects Classes.ClassFlow
open GeneratorMeta (V key)
open Classes (Address)
open Flow.Effect (Implements)
open Flow.ObjectEffect (normal normal_iff)

variable {h t : World} {p : Program} {q : Query} {a : Address}

variable {strict : Bool}

theorem untouched {b b'} (ran : Flow.Runs machine (command p b q) h b' t) :
    ∃ a u, Active p h a u ∧ u.nodes.length ≠ a.receiver ∧
      Classes.findSlot t a = some (.field (.number (.ofNat p.stored))) :=
  (command_iff.mp ran).untouched

def compile (p : Program) : ProgramStep Unit :=
  normal (declaration 4 p.decl) fun _ =>
  (commands p ⟨p.initial,0⟩ p.calls).bind fun _ => .done ()

def Execution (p : Program) (h : World) :=
  Flow.VM.Trace expand (Flow.VM.start (compile p) standard) (Flow.VM.start (.done ()) h)

theorem execution_iff : Execution p h ↔ Passed strict p h := by
  rw [Execution,Flow.VM.execution_iff,compile,normal_iff]
  constructor
  · rintro ⟨⟨⟩,_,entry,rest⟩
    obtain ⟨_,_,ran,last⟩ := Flow.Runs.bind_iff.mp rest
    cases last
    exact ⟨_,_,(declaration_iff ..).mp entry,commands_iff.mp ran,rfl⟩
  · rintro ⟨_,⟨_,n,i⟩,entry,ran,rfl⟩
    exact ⟨(),_,(declaration_iff ..).mpr entry,Flow.Runs.bind_iff.mpr
      ⟨⟨n,i⟩,_,commands_iff.mpr ran,.done ..⟩⟩

theorem exact_count (ok : Execution p h) :
    ∃ u, p.initialize = some u ∧ Evaluates p ⟨p.initial,0⟩ u p.calls
      ⟨p.initial + p.calls.length * 3,p.calls.length⟩ h := by
  obtain ⟨_,entry,ran⟩ := ((execution_iff (strict := false)).mp ok).finalCount
  exact ⟨_,entry,Flow.VM.execution_iff.mpr (commands_iff.mpr ran)⟩

theorem unique (one : Execution p h) (two : Execution p t) : h = t :=
  ((Flow.VM.execution_iff.mp one).deterministic (Flow.VM.execution_iff.mp two)).2

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p h, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Execution p h

theorem pass_iff {effective} : Pass strict effective ↔ ClassPrivateBase.Pass strict effective := by
  constructor
  · rintro ⟨_,_,_,lex,parsed,ran⟩
    exact ⟨_,_,_,lex,parsed,execution_iff.mp ran⟩
  · rintro ⟨_,_,_,lex,parsed,ok⟩
    exact ⟨_,_,_,lex,parsed,execution_iff.mpr ok⟩

end JsProof.Test262.ClassPrivateBase.BaseFlow

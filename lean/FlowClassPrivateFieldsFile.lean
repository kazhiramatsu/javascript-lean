import FlowClassPrivateFieldsEarly
import FlowClassPrivateFieldsRatio
import FlowClassPrivateFieldsChain
import Test262ClassPrivateFields

/-! The source profile's Script mode controls callback this. All paths
    start from the same realm and preserve the exact terminal heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ClassPrivateFields.FieldFlow
open Values Objects Classes.ClassFlow
open GeneratorMeta (V key)
open Classes (Address)
open Flow.ObjectEffect (normal normal_iff)

variable {h t : World} {a : Address}

variable {strict : Bool} {p : Program}

def compile (strict : Bool) : Program → ProgramStep Unit
  | .chain c => chain c
  | .ratio q => ratio q
  | .early p => early strict p

def Execution (strict : Bool) (p : Program) (h : World) :=
  Flow.VM.Trace expand (Flow.VM.start (compile strict p) ClassPrivateBase.standard)
    (Flow.VM.start (.done ()) h)

theorem execution_iff : Execution strict p h ↔ Passed strict p h := by
  rw [Execution,Flow.VM.execution_iff]
  cases p with
  | chain => exact chain_iff
  | ratio => exact ratio_iff
  | early => exact early_iff

theorem unique (one : Execution strict p h) (two : Execution strict p t) : h = t :=
  ((Flow.VM.execution_iff.mp one).deterministic (Flow.VM.execution_iff.mp two)).2

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p h, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Execution strict p h

theorem pass_iff {effective} : Pass strict effective ↔ ClassPrivateFields.Pass strict effective := by
  constructor
  · rintro ⟨_,_,_,lex,parsed,ran⟩
    exact ⟨_,_,_,lex,parsed,execution_iff.mp ran⟩
  · rintro ⟨_,_,_,lex,parsed,ok⟩
    exact ⟨_,_,_,lex,parsed,execution_iff.mpr ok⟩

end JsProof.Test262.ClassPrivateFields.FieldFlow

import FlowDeleteOperator
import Test262Delete

/-!
The source profile supplies the operand and heap, including the
initialization status of a super reference. Run the operator before
checking the class of the exception in the heap it actually returned.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.DeleteComposition.Reference
open Objects
open JsProof.Flow.ObjectEffect (Code lift atomic)

def expand (p : Delete.Plan) : Code ObjectBox.State Delete.Plan (Objects.Completion Bool) Bool :=
  operator (Delete.hooks p.property) p.strict (lift p.operand)

def Evaluates (p : Delete.Plan) (result : Objects.Completion Bool) (t : ObjectBox.World) : Prop :=
  Flow.VM.Trace expand (Flow.VM.start (.send p) p.start) (Flow.VM.start (.done result) t)

variable {p : Delete.Plan} {result : Objects.Completion Bool} {t : ObjectBox.World}

theorem evaluates_iff : Evaluates p result t ↔ p.Deletes (result,t) := by
  rw [Evaluates,Flow.VM.execution_iff,Flow.Runs.send_iff]
  exact ⟨fun ok => (operator_iff (atomic _)).mp ok.2,
    fun ok => ⟨trivial,(operator_iff (atomic _)).mpr ok⟩⟩

theorem run_iff : Evaluates p result t ↔ p.run = some (result,t) :=
  evaluates_iff.trans Deletion.run_iff.symm

theorem unique {other u} (a : Evaluates p result t) (b : Evaluates p other u) :
    result = other ∧ t = u :=
  Prod.mk.inj (Option.some.inj ((run_iff.mp a).symm.trans (run_iff.mp b)))

def Accepted (strict : Bool) (program : Delete.Program) (h : ObjectBox.World) : Prop :=
  ∃ plan exit, program.code.plan strict = some plan ∧ Evaluates plan exit h ∧
    Delete.accepts program.expected exit h = true

theorem accepted_iff {strict program} :
    Accepted strict program t ↔ Delete.Passed strict program t := by
  constructor
  · rintro ⟨_,_,setup,ran,checked⟩
    exact ⟨_,_,setup,evaluates_iff.mp ran,checked⟩
  · rintro ⟨_,_,setup,ran,checked⟩
    exact ⟨_,_,setup,evaluates_iff.mpr ran,checked⟩

def Pass (strict : Bool) (src : String) : Prop :=
  ∃ ts program h, LexedWith Delete.lexAll strict src ts ∧ Delete.parse ts = some program ∧
    Accepted strict program h

theorem pass_iff {strict src} : Pass strict src ↔ Delete.Pass strict src := by
  constructor
  · rintro ⟨_,_,_,lex,parsed,ok⟩; exact ⟨_,_,_,lex,parsed,accepted_iff.mp ok⟩
  · rintro ⟨_,_,_,lex,parsed,ok⟩; exact ⟨_,_,_,lex,parsed,accepted_iff.mpr ok⟩

end JsProof.Test262.DeleteComposition.Reference

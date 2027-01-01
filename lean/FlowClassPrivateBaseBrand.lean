import FlowClassPrivateFieldsAccess
import Test262ClassPrivateBaseBrand

/-! Private reads can return a function reference as well as a primitive.
    A nullish receiver fails before slot lookup. A primitive wrapper is
    allocated before an unsuccessful brand check and is retained. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ClassPrivateBase.BaseFlow
open Values Objects Classes.ClassFlow
open GeneratorMeta (V key)
open Classes (Address)
open Flow.Effect (Implements)
open Flow.ObjectEffect (normal normal_iff)

variable {h t : World} {p : Program} {q : Query} {a : Address}

def operation (a : Address) : Option Datum → Operation V
  | none =>
    .read fun h =>
    match Classes.findSlot h a with
    | some (.method id) => .done (.normal (.object id))
    | _ => transform (readSlot 4 a) (Outcome.map Value.primitive)
  | some d => transform (writeSlot 4 a d) (Outcome.map Value.primitive)

theorem operation_iff (a v) : Implements machine (operation a v)
    (fun h => ClassPrivateBase.operation h a v) := by
  cases v with
  | none =>
    intro s out u
    dsimp only [operation,ClassPrivateBase.operation,CompoundPrivate.read]
    rw [Flow.Runs.read_iff]
    cases Classes.findSlot s a with
    | none => exact transformed (read_slot (calls 4) a) (Outcome.map Value.primitive)
    | some slot =>
      cases slot with
      | method => exact Implements.done _
      | _ => exact transformed (read_slot (calls 4) a) (Outcome.map Value.primitive)
  | some d => exact transformed (write_slot (calls 4) a d) (Outcome.map Value.primitive)

def evaluate (owner serial : Nat) (q : Query) : Operation V :=
  Flow.ObjectEffect.next (ClassPrivateFields.FieldFlow.coerce (q.receiver.value serial))
    fun obj => operation (addr obj owner) q.value

theorem evaluate_iff (owner serial q) : Implements machine (evaluate owner serial q)
    (fun h => ClassPrivateBase.evaluate h owner serial q) :=
  Flow.ObjectEffect.chain
    (g := fun i h => ClassPrivateBase.operation h (addr i owner) q.value)
    (Flow.ObjectEffect.atomic _) (fun i => operation_iff (addr i owner) _)

def failAt (owner serial : Nat) (q : Query) : ProgramStep Unit :=
  (witness fun h => Classes.findSlot h (addr h.nodes.length owner) = none).bind fun _ =>
  (evaluate owner serial q).bind fun
    | .typeError => .done ()
    | _ => .blocked "private operation did not fail with TypeError"

theorem failed_iff {owner serial} :
    Flow.Runs machine (failAt owner serial q) h () t ↔ Failed h owner serial q t := by
  rw [failAt,claim_bind (witness_iff _),Flow.Runs.bind_iff,← failure_iff]
  constructor
  · rintro ⟨missing,out,_,ran,last⟩
    cases out <;> cases last
    exact GeneratorMeta.repack (by rw [decide_eq_true missing];rfl)
      (GeneratorMeta.repack ((evaluate_iff ..).mp ran) rfl)
  · intro ok
    obtain ⟨_,checked,more⟩ := GeneratorMeta.unpack ok
    obtain ⟨⟨out,_⟩,ran,last⟩ := GeneratorMeta.unpack more
    cases out <;> cases last
    exact ⟨of_decide_eq_true (GeneratorMeta.guarded checked),_,_,(evaluate_iff ..).mpr ran,.done ..⟩

end JsProof.Test262.ClassPrivateBase.BaseFlow

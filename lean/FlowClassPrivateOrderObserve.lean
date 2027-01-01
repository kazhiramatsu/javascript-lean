import FlowClassPrivateOrderAttempt

/-! Inspect the actual completion. Harness errors and reference errors
    are distinguished by constructor lookup on the resulting heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ClassPrivateOrder.OrderFlow
open Values Objects Classes.ClassFlow
open GeneratorMeta (V key num)
open Classes (Address)
open Flow (Runs)
open Flow.Effect (Implements)
open Flow.ObjectEffect (next chain lift atomic)

variable {h t : World} {a : Address} {s : Subject}
open ClassPrivateBase.BaseFlow (operation operation_iff)

def observe (target : Option Address) (out : Objects.Completion V) : Expected → ProgramStep Unit
  | .type => match out with
    | .typeError => .done ()
    | _ => .blocked "expected TypeError"
  | .reference => match out with
    | .throwValue (.object id) => witness fun h => isReference h id = true
    | _ => .blocked "expected ReferenceError"
  | .harness => match out with
    | .throwValue e => witness fun h => Classes.isHarnessError h (.throwValue e) = true
    | _ => .blocked "expected thrown harness error"
  | .stored v => match out with
    | .normal _ => choose target fun a =>
      Flow.ObjectEffect.normal (operation a none) fun actual => expect actual (.primitive (.text v))
    | _ => .blocked "expected stored value"

theorem observe_iff {target out expected} :
    Runs machine (observe target out expected) h () t ↔ Observed target (out,h) expected t := by
  constructor
  · intro ran
    cases expected with
    | type =>
      cases out <;> cases ran
      exact ⟨rfl,rfl⟩
    | reference =>
      cases out with
      | throwValue e =>
        cases e with
        | object id =>
          obtain ⟨checked,rfl⟩ := (witness_iff _).mp ran
          exact ⟨id,rfl,search_iff.mpr (of_decide_eq_true checked),rfl⟩
        | _ => cases ran
      | _ => cases ran
    | harness =>
      cases out with
      | throwValue v =>
        obtain ⟨seen,rfl⟩ := (witness_iff _).mp ran
        exact ⟨v,rfl,(Classes.recognized_iff ..).mp seen,rfl⟩
      | _ => cases ran
    | stored v =>
      cases out with
      | normal ret =>
        obtain ⟨_,found,more⟩ := choose_iff.mp ran
        obtain ⟨_,_,seen,last⟩ := Flow.ObjectEffect.normal_iff.mp more
        obtain ⟨rfl,rfl⟩ := expect_iff.mp last
        exact ⟨ret,_,rfl,found,(operation_iff _ none).mp seen⟩
      | _ => cases ran
  · intro seen
    cases expected with
    | type =>
      obtain ⟨same,eq⟩ := seen
      cases same
      cases eq
      exact .done ..
    | reference =>
      obtain ⟨id,same,found,eq⟩ := seen
      cases same
      cases eq
      exact (witness_iff _).mpr ⟨decide_eq_true found.run,rfl⟩
    | harness =>
      obtain ⟨v,same,found,eq⟩ := seen
      cases same
      cases eq
      exact (witness_iff _).mpr ⟨(Classes.recognized_iff ..).mpr found,rfl⟩
    | stored v =>
      obtain ⟨ret,addr,same,rfl,read⟩ := seen
      cases same
      exact Flow.ObjectEffect.normal_iff.mpr
        ⟨_,_,(operation_iff addr none).mpr read,expect_iff.mpr ⟨rfl,rfl⟩⟩

end JsProof.Test262.ClassPrivateOrder.OrderFlow

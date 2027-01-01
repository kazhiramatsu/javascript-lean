import FlowClassPrivateBaseActive

/-! Model the harness constructor and prototype as shared objects. The
    throw itself returns a fresh instance before its constructor check. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ClassPrivateBase.BaseFlow
open Values Objects Classes.ClassFlow
open GeneratorMeta (V key)
open Classes (Address)
open Flow.Effect (Implements)
open Flow.ObjectEffect (normal normal_iff)

variable {h t : World} {p : Program} {q : Query} {a : Address}
open Classes (errorConstructor errorPrototype errorInstance throwHarness ensureErrorClass)
open ClassPrivateFields.FieldFlow (allocate)

def ensure : ProgramStep (ObjectId × ObjectId) :=
  .read fun h =>
  match h.extra.errorClass with
  | some pair => .done pair
  | none =>
    let ctor := h.nodes.length
    let proto := ctor + 1
    (allocate (errorConstructor proto)).bind fun _ =>
    (allocate (errorPrototype ctor)).bind fun _ =>
    .read fun u =>
    .write {u with extra := {u.extra with errorClass := some (ctor,proto)}} (.done (ctor,proto))

theorem ensure_iff {ids} :
    Flow.Runs machine ensure h ids t ↔ ensureErrorClass h = (ids,t) := by
  rw [ensure,Flow.Runs.read_iff,ensureErrorClass]
  cases h.extra.errorClass with
  | some => rw [Flow.Runs.done_iff,pair_iff (b := (ids,t))]
  | none =>
    dsimp only [ClassPrivateFields.FieldFlow.allocate]
    rw [allocate_step,allocate_step,Flow.Runs.read_iff,Flow.Runs.write_iff,
      Flow.Runs.done_iff,pair_iff (b := (ids,t))]

def harnessThrow (message : Text) : Operation Datum :=
  ensure.bind fun ids =>
  (allocate (errorInstance ids.2 message)).bind fun id =>
  .done (.throwValue (.object id))

theorem throw_iff {message out} :
    Flow.Runs machine (harnessThrow message) h out t ↔ throwHarness h message = (out,t) := by
  rw [harnessThrow,Flow.Runs.bind_iff,Classes.throwHarness]
  constructor
  · rintro ⟨_,_,ready,more⟩
    rw [ensure_iff.mp ready]
    rw [ClassPrivateFields.FieldFlow.allocate,allocate_step,Flow.Runs.done_iff] at more
    exact pair_iff.mpr more
  · intro eq
    exact ⟨_,_,ensure_iff.mpr rfl,allocate_step.mpr
      (Flow.Runs.done_iff.mpr (pair_iff.mp eq))⟩

def recognize : ProgramStep Unit :=
  (harnessThrow []).bind fun
    | .throwValue e => witness fun u => Classes.isHarnessError u (.throwValue e) = true
    | _ => .blocked "no thrown value"

theorem recognize_iff :
    Flow.Runs machine recognize (materialize h) () t ↔ Raised h t := by
  rw [recognize,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨out,_,raised,last⟩
    cases out with
    | normal | typeError => cases last
    | throwValue =>
      obtain ⟨ok,rfl⟩ := (witness_iff _).mp last
      exact ⟨_,throw_iff.mp raised,(Classes.recognized_iff ..).mp ok⟩
  · rintro ⟨_,raised,ok⟩
    exact ⟨_,_,throw_iff.mpr raised,(witness_iff _).mpr
      ⟨(Classes.recognized_iff ..).mpr ok,rfl⟩⟩

end JsProof.Test262.ClassPrivateBase.BaseFlow

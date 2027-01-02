import FlowEvalForeignCall

/-!
The parsed string is recovered from the evaluation itself. Only the
home store supplies the value returned through the saved result cell.
The temporary local environment is popped after the assignment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalForeignComposition
open Flow.Linear
open GeneratorMeta (V key ascii num)
open Values (Text)
open EvalCells (Store top root inside localFrame localId)
open EvalCellsComposition (readValue readValue_iff readValue_eq reserve declare declare_eq)
open EvalOtherRealm (Realm Realms evalId otherRef otherEvalRef reference fresh)
open EvalOtherRealmComposition (atRealm at_eq at_iff indirect routed allocate)
open EvalForeign (text allocated before after home away finalState)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique lift_store)
variable {s t u : Store} {w z : Realms} {v : V} {caller : Bool} {code outer remote : Text}
  {p : EvalForeign.Program}

theorem selected_iff : Trace (dispatch caller code) (before outer) () z ↔
    ∃ remote, EvalForeign.inner code = some remote ∧ z = after outer remote := by
  constructor
  · intro ran
    cases read : EvalForeign.inner code with
    | some value => exact ⟨value,rfl,(unique ran (selected read ..)).2⟩
    | none =>
      have unsupported : EvalForeign.engine.parse code = none := by
        dsimp only [EvalForeign.engine]
        rw [read]; rfl
      obtain ⟨_,_,lookup,tail⟩ := bind_iff.mp ran
      have ok : Trace loading (before outer) otherEvalRef (before outer) := by
        rw [Trace,trace_iff,loading_eq]
        change ((EvalForeign.loading (home outer)).map _) = _
        rw [(EvalForeign.localEval _).2.2.1];rfl
      obtain ⟨rfl,rfl⟩ := unique ok lookup
      obtain ⟨_,rest⟩ := require_iff.mp (Flow.VM.execution_iff.mp tail)
      obtain ⟨_,_,entered,_⟩ := Flow.Runs.bind_iff.mp rest
      have entered := (routed (callee:=otherEvalRef) (r:=.other) rfl).mp
        (Flow.VM.execution_iff.mpr entered)
      exact False.elim (EvalTransfer.unsupported rfl unsupported entered.1)
  · rintro ⟨remote,read,rfl⟩;exact selected read ..

def save : Code Store Unit :=
  (readValue inside root "x").bind fun x =>
    (globals.lift id (EvalObject.put (key "result") x)).bind fun _ =>
      modify fun s => {s with memory := []}

theorem save_eq (s) : store save s = EvalForeign.save s := by
  rw [save,store_bind,readValue_eq,EvalForeign.save]
  cases EvalCells.readValue s inside root "x" with
  | none => rfl
  | some value =>
    dsimp only [Bind.bind,Option.bind,Option.map]
    rw [store_then,lift_store,EvalObject.put_eq]
    dsimp only [globals,projection]
    cases LexicalDynamic.put s.script.globals (key "result") value <;> rfl

def finish (expected : Text) : Code Store Unit :=
  save.bind fun _ => (readValue top root "result").bind fun seen =>
    require (seen = text expected) (.done ())

theorem finish_iff {expected} : Trace (finish expected) (home outer) () t ↔
    outer = expected ∧ t = finalState outer := by
  have saved : Trace save (home outer) () (finalState outer) := by
    rw [Trace,store_trace,save_eq]; exact (EvalForeign.observe outer []).assigned
  have get : Trace (readValue top root "result") (finalState outer) (text outer)
      (finalState outer) := readValue_iff.mpr ⟨(EvalForeign.observe outer []).result,rfl⟩
  constructor
  · intro run
    obtain ⟨_,write,rest⟩ := then_iff.mp run
    cases (unique write saved).2
    obtain ⟨_,_,read,done⟩ := bind_iff.mp rest
    obtain ⟨rfl,rfl⟩ := unique get read
    obtain ⟨eq,last⟩ := require_iff.mp (Flow.VM.execution_iff.mp done)
    exact ⟨Values.Datum.text.inj (Objects.Value.primitive.inj eq),
      (Flow.Runs.done_iff.mp last).2.symm⟩
  · rintro ⟨rfl,rfl⟩
    exact then_iff.mpr ⟨_,saved,bind_iff.mpr
      ⟨_,_,get,Flow.VM.execution_iff.mpr (require_iff.mpr ⟨rfl,.done⟩)⟩⟩

end JsProof.Test262.EvalForeignComposition

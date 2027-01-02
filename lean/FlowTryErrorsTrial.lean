import FlowTryErrorsCall
import FlowLinearChange

/-!
Initialize the trial's mark and optional finalizer cell. Catch consumes
the thrown identity, then the finalizer may overwrite its own cell but
never the handler's normal value in this fragment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TryErrorsComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open ErrorFamily (World)
open GeneratorMeta (V)
open TryErrors (Trial Invocation Argument ops calls)
open TryFlowComposition (Block Catch Handles Cleans Implements protect)
open Values (Text)
variable {s t : Store} {trial : Trial} {h u : World} {v : V}

def start (p : Trial) : Code Store Unit :=
  .read fun a =>
    let initial := if p.cleanup.isSome then {a with fin := some 0} else a
    .write initial <| .read fun b =>
      match p.mark with
      | .none => .done ()
      | .third => .write {b with third := some 0} (.done ())
      | .sixth => .write {b with sixth := some 0} (.done ())

theorem start_eq (p : Trial) (a : Store) :
    store (start p) a = some (p.start a) := by
  rw [start,Trial.start]
  cases p.mark <;> rfl

def finish (p : Trial) : Option (Block Store V) := p.cleanup.map fun last =>
  .read fun a => .write {a with fin := some last.assigned}
    (.done (.normal (some (.primitive (.number (.ofNat last.assigned))))))

theorem cleans (p : Trial) : Cleans (finish p) p.finish := by
  rw [finish,Trial.finish]
  cases p.cleanup with
  | none => trivial
  | some => exact fun _ => rfl

def step (p : Trial) : Code Store Unit :=
  (start p).bind fun _ =>
    (protect .undef (attempt p) (some (handler p)) (finish p)).bind fun
      | .normal _ => .read fun a => insist (p.observe a) (.done ())
      | _ => .blocked "unhandled completion"

theorem step_eq (p : Trial) (a : Store) :
    store (step p) a = TryErrors.trial p a := by
  rw [step,store_prefix (start_eq ..),TryErrors.trial]
  apply store_on (TryFlowComposition.protect_eq (attempt_eq p) (handles p) (cleans p) ..)
  intro result b
  cases result with
  | normal => exact store_test ..
  | _ => rfl

theorem step_iff : Trace (step trial) s () t ↔ TryErrors.Passed trial s t := by
  rw [Trace,store_trace,step_eq,TryErrors.trial_iff]

theorem consumed : Trace (step trial) s () t ↔
    ∃ value a b, Trace (create trial.call) (trial.start s).world value a ∧
      Trace (string value) a trial.expected b ∧
      t = trial.commit {trial.start s with world := b} ∧ trial.observe t = true := by
  rw [step_iff,TryErrors.consumed_iff]
  constructor
  · rintro ⟨_,_,_,made,read,rest⟩
    exact ⟨_,_,_,create_iff.mpr made,string_iff.mpr read,rest⟩
  · rintro ⟨_,_,_,made,read,rest⟩
    exact ⟨_,_,_,create_iff.mp made,string_iff.mp read,rest⟩

theorem observes (ok : Trace (step trial) s () t) :
    ∃ i a heap name msg, Trace (create trial.call) (trial.start s).world (.object i) a ∧
      (trial.start s).world.heap.node i = none ∧ a.role i = .instanceData ∧
      Trace (ErrorTextComposition.field ops calls i Objects.ErrorText.nameKey
        Objects.ErrorText.defaultName) a.heap (.normal name) heap ∧
      Trace (ErrorTextComposition.field ops calls i Objects.ErrorText.messageKey [])
        heap (.normal msg) t.world.heap ∧ trial.expected = Objects.ErrorText.join name msg ∧
      Text.Representable trial.expected := by
  obtain ⟨_,_,_,_,_,made,fresh,role,left,right,remainder⟩ := (step_iff.mp ok).observes
  exact ⟨_,_,_,_,_,create_iff.mpr made,fresh,role,ErrorTextComposition.field_iff.mpr left,
    ErrorTextComposition.field_iff.mpr right,remainder⟩

end JsProof.Test262.TryErrorsComposition

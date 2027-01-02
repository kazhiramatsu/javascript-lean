import FlowErrorFamilySubclass
import FlowErrorFamilyVerify
import FlowEvalCollect

/-!
Non-observing commands still change the realm. Check the exact assertion
operands after their evaluations and emit the descriptor from before a
successful helper probe.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ErrorFamilyComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open ErrorFamily (World Family Role Message Term Expect Helpers Command Event)
open GeneratorMeta (V key str flag fn link)
open Objects (ObjectId Descriptor Key)
open Values (Text)
variable {s t : World} {i : ObjectId} {x : String} {v : V} {m : Message}

def step : Command → Code World (List Event)
  | .extend name f => (extend name f).bind fun _ => .done []
  | .declare name e => (term e).bind fun a =>
    (register name a).bind fun _ => .done []
  | .customize name y => (customize name y).bind fun _ => .done []
  | .invoke e => (term e).bind fun _ => .done []
  | .same a b => (term a).bind fun left => (term b).bind fun right =>
    insist (Properties.same left right) (.done [.same left right])
  | .truth a => (term a).bind fun value =>
    insist (Properties.same value (flag true)) (.done [.truth value])
  | .verify obj k q => (verify obj k q).bind fun pair =>
    .done [.verified pair.1 (.string k) pair.2]

theorem step_eq (c : Command) (h : World) :
    effect (step c) h = ErrorFamily.step h c := by
  cases c with
  | extend =>
    rw [step,resume,extend_eq,ErrorFamily.step]
    rfl
  | declare =>
    rw [step,sequence,term_eq,ErrorFamily.step]
    apply continue_eq
    rintro ⟨a,u⟩
    dsimp only
    rw [resume,register_eq]; rfl
  | customize =>
    rw [step,resume,customize_eq,ErrorFamily.step]; rfl
  | invoke =>
    rw [step,sequence,term_eq,ErrorFamily.step]
    apply continue_eq
    rintro ⟨a,u⟩; rfl
  | same =>
    rw [step,sequence,term_eq,ErrorFamily.step]
    apply continue_eq
    rintro ⟨a,u⟩
    dsimp only
    rw [sequence,term_eq]
    apply continue_eq
    rintro ⟨b,w⟩
    exact test ..
  | truth =>
    rw [step,sequence,term_eq,ErrorFamily.step]
    apply continue_eq
    rintro ⟨a,u⟩
    exact test ..
  | verify obj k q =>
    rw [step,sequence,verify_eq,ErrorFamily.step]
    rcases h.verify obj k q with _|⟨_,_,_⟩ <;> rfl

variable {c : Command} {cs ds : List Command} {log : List Event}

theorem step_iff : Trace (step c) s log t ↔ ErrorFamily.Step s c (log,t) := by
  rw [Trace,trace_iff,step_eq,ErrorFamily.step_iff]

def run := EvalCollect.run step

theorem append : Trace (run (cs ++ ds)) s log t ↔
    ∃ a mid b, Trace (run cs) s a mid ∧ Trace (run ds) mid b t ∧ log = a ++ b :=
  EvalCollect.append

theorem run_iff : Trace (run cs) s log t ↔ ErrorFamily.Ran s cs (log,t) := by
  constructor
  · intro path
    induction cs generalizing s log with
    | nil =>
      obtain ⟨rfl,rfl⟩ := EvalCollect.nil.mp path
      exact .done
    | cons c cs ih =>
      obtain ⟨_,_,_,one,rest,rfl⟩ := EvalCollect.cons.mp path
      exact .more (step_iff.mp one) (ih rest)
  · intro ran
    generalize out : (log,t) = result at ran
    have lift : Trace (run cs) s result.1 result.2 := by
      clear out
      induction ran with
      | done => exact EvalCollect.nil.mpr ⟨rfl,rfl⟩
      | more one _ ih =>
        exact EvalCollect.cons.mpr ⟨_,_,_,step_iff.mpr one,ih,rfl⟩
    rw [← out] at lift
    exact lift

theorem count (path : Trace (run cs) s log t) :
    log.length = (cs.filter Command.observes).length := (run_iff.mp path).count

end JsProof.Test262.ErrorFamilyComposition

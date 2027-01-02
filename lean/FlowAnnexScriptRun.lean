import FlowAnnexScriptProjection

/-!
The snapshot slot, if present, is a Script declaration. Functions in
the caller frame publish through nondeletable cells. Returning from the
wrapper releases its locals before evaluating the global assertions.
Without the wrapper, the last completion flows directly into the suffix.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AnnexScriptComposition
open Objects Flow.Linear AnnexScript
open AnnexEval (State Home V Form Block Command Slot Name Outcome)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff step step_iff series)
variable {home : Home} {cs xs ys : AnnexEval.Code} {prior value : Option V} {policy : Policy}
  {s t u : State} {strict flag : Bool} {p : AnnexScript.Program}


open AnnexEvalComposition (setup setup_eq instantiate instantiate_iff run run_iff)
variable {body : Outcome} {r : State}

def release (slot : Option Slot) (v : Option V) : Code State (Option V) :=
  match slot with
  | none => .done v
  | some _ => .read fun s => .write {s with locals := {}} (.done (some .undef))

theorem release_eq (p : AnnexScript.Program) (v : Option V) (s : State) :
    effect (release p.slot v) s = some (p.resume (v,s)) := by
  unfold AnnexScript.Program.resume
  cases p.slot <;> rfl

def resume (p : AnnexScript.Program) (v : Option V) :=
  (release p.slot v).bind (run .global p.rest)

theorem resume_iff :
    Trace (resume p prior) u value r ↔
      AnnexEval.Trace .global p.rest (p.resume (prior,u)).1 (p.resume (prior,u)).2 (value,r) := by
  rw [Trace,trace_iff,resume,Flow.Linear.sequence,release_eq]
  exact trace_iff.symm.trans run_iff

def execute (policy : Policy) (p : AnnexScript.Program) :=
  (setup p.slot).bind fun _ =>
    (instantiate p.home false p.body).bind fun _ =>
      (statements policy p.home p.body none).bind (resume p)

def Stages (policy : Policy) (p : AnnexScript.Program) (s t : State) (body out : Outcome) :=
  Trace (setup p.slot) {} () s ∧
  Trace (instantiate p.home false p.body) s () t ∧
  Trace (statements policy p.home p.body none) t body.1 body.2 ∧
  Trace (resume p body.1) body.2 out.1 out.2

theorem stages_iff :
    Stages policy p s t body (value,r) ↔ Executed policy p s t body (value,r) := by
  have first : Trace (setup p.slot) {} () s ↔ AnnexEval.setup p.slot = some s := by
    rw [Trace,store_trace,setup_eq]
  rw [Stages,first,instantiate_iff,statements_iff,resume_iff]
  exact ⟨fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩,fun h => ⟨h.setup,h.initial,h.trace,h.checks⟩⟩

theorem execute_stages : Trace (execute policy p) {} value r ↔
    ∃ s t body, Stages policy p s t body (value,r) := by
  unfold execute
  constructor
  · intro h
    obtain ⟨s,a,next⟩ := then_iff.mp h
    obtain ⟨t,b,next⟩ := then_iff.mp next
    obtain ⟨v,u,c,d⟩ := bind_iff.mp next
    exact ⟨s,t,(v,u),a,b,c,d⟩
  · rintro ⟨_,_,⟨v,u⟩,a,b,c,d⟩
    exact then_iff.mpr ⟨_,a,then_iff.mpr ⟨_,b,bind_iff.mpr ⟨v,u,c,d⟩⟩⟩

theorem execute_iff : Trace (execute policy p) {} value r ↔ AnnexScript.Runs policy p (value,r) :=
  execute_stages.trans
    (exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => stages_iff)

theorem run_equiv :
    Trace (execute standard p) {} value r ↔ AnnexScript.run p = some (value,r) :=
  execute_iff.trans AnnexScript.run_iff.symm

end JsProof.Test262.AnnexScriptComposition

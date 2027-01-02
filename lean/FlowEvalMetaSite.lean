import FlowEvalMetaEvaluate

/-!
Check the complete recovered text against the actual this environment
before transferring control to the body. An invalid computed property,
an invalid super call or a disallowed target produces SyntaxError in the
unmodified input state. Unsupported source has no run.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalMetaComposition
open Flow.Linear
open GeneratorMeta (V key num str ascii)
open Values (Text)
open EvalScopes (Call)
open EvalMeta (Heap Frame Memory Body SiteInfo initial inner unexpected syntaxCtor targetId
  homeId methodId home mark save)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {h t u : Heap} {caller strict direct : Bool} {text name : Text} {v : V}
  {site : SiteInfo} {b : Body} {c : Call} {out : EvalResult.Completion}


def scope : Classes.FieldEval.Scope → Code Heap Classes.FieldEval.Context
  | .binding ctx => .done ctx
  | .lexical outer => .read fun _ => scope outer

theorem scope_eq (c : Classes.FieldEval.Scope) (h : Heap) :
    effect (scope c) h = some (c.thisContext,h) := by
  induction c with
  | binding => rfl
  | lexical c ih => exact ih

def environment (site : SiteInfo) (direct : Bool) :=
  if direct then scope (Classes.FieldEval.Scope.surround site.frame.context site.arrows)
  else .done Classes.FieldEval.global

theorem environment_eq (site : SiteInfo) (direct : Bool) (h : Heap) :
    effect (environment site direct) h = some (site.env direct,h) := by
  cases direct
  · rfl
  · exact scope_eq ..

def checked (site : SiteInfo) (direct : Bool) (text : Text) :
    Code Heap (EvalResult.Decoded Body) :=
  fetch (inner text) fun b => (environment site direct).bind fun ctx =>
    match Classes.FieldEval.checkSyntax ctx b.syntaxView with
    | some _ => .done .syntaxError
    | none => .done (.body false b)

theorem checked_eq (site : SiteInfo) (direct : Bool) (text : Text) (h : Heap) :
    effect (checked site direct text) h = (EvalMeta.decode site direct text).map fun d => (d,h) := by
  rw [checked,Flow.Linear.lookup,EvalMeta.decode]
  cases inner text with
  | none => rfl
  | some b =>
    dsimp only [Bind.bind,Option.bind,EvalMeta.violation]
    rw [sequence,environment_eq]
    dsimp only [Bind.bind,Option.bind]
    cases Classes.FieldEval.checkSyntax (site.env direct) b.syntaxView <;> rfl

def run (site : SiteInfo) (caller : Bool) (c : Call) :=
  (checked site c.direct c.text).bind
    (EvalTransfer.enter (emit site) ⟨caller,c.direct⟩)

theorem run_eq (site : SiteInfo) (caller : Bool) (c : Call) (h : Heap) :
    effect (run site caller c) h = EvalMeta.run site caller c h := by
  rw [EvalMeta.run,←EvalTransfer.perform_eq (modeled site c.direct),run,sequence,checked_eq]
  unfold EvalTransfer.perform
  dsimp only [EvalResult.asText,insist,EvalMeta.engine]
  rw [ite_eq_left rfl]
  cases EvalMeta.decode site c.direct c.text <;> rfl

theorem run_iff :
    Trace (run site caller c) h out t ↔ EvalMeta.Runs site caller c h out t := by
  rw [Trace,trace_iff,run_eq,EvalMeta.run_iff]

theorem syntax_iff :
    Trace (run site caller c) h .syntaxError t ↔ t = h ∧
      ∃ b reason, inner c.text = some b ∧
        Classes.FieldEval.Violation (site.env c.direct) b.syntaxView reason := by
  constructor
  · rw [run,bind_iff]
    rintro ⟨d,u,checked,tail⟩
    rw [Trace,trace_iff,checked_eq,EvalMeta.decode] at checked
    cases parsed : inner c.text with
    | none => rw [parsed] at checked;cases checked
    | some b =>
      rw [parsed] at checked
      dsimp only [Bind.bind,Option.bind] at checked
      cases why : EvalMeta.violation site c.direct b with
      | some reason =>
        rw [why] at checked;cases checked
        exact ⟨(done_iff.mp tail).2.symm,b,reason,rfl,EvalMeta.reason_iff.mp why⟩
      | none =>
        rw [why] at checked;cases checked
        rw [EvalTransfer.enter,bind_iff] at tail
        obtain ⟨out,w,ran,done⟩ := tail
        obtain ⟨v,rfl⟩ := result_normal ran
        cases (done_iff.mp done).1
  · rintro ⟨rfl,b,r,parsed,why⟩
    exact run_iff.mpr (EvalMeta.syntax_first parsed (EvalMeta.reason_iff.mpr why))

theorem skip_computed (parsed : inner text = some .computed) (caller h v n) :
    Trace (run ⟨.ordinary v,n⟩ caller ⟨true,text⟩) h .syntaxError h :=
  run_iff.mpr (EvalMeta.computed_skip parsed caller h v n)

theorem skip_arguments (parsed : inner text = some (.superCall .argument))
    (caller h home receiver n) :
    Trace (run ⟨.method home receiver,n⟩ caller ⟨true,text⟩) h .syntaxError h :=
  run_iff.mpr (EvalMeta.arguments_skip parsed caller h home receiver n)

theorem indirect (parsed : inner text = some b) (caller h site) :
    Trace (run site caller ⟨false,text⟩) h .syntaxError h :=
  run_iff.mpr (EvalMeta.indirect_rejected parsed site caller h)

end JsProof.Test262.EvalMetaComposition

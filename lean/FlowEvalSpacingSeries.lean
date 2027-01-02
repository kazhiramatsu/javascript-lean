import FlowEvalSpacingValue
import FlowSeries

/-!
Each assertion executes its argument via direct eval, then evaluates
the right operand. A missing expected string selects a second field
read. Programs concatenate with the same projected binding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalSpacingComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Values (Text)
open GeneratorMeta (V num key)
open ClassicForDeep (Cell)
open ClassicForEmpty (evalVar)
open EvalSpacing (Term Site infinity engine written)
open AccessorCatalogue (realm callable)
variable {call : Objects.Calls Unit} {s t u : Cell} {strict : Bool} {text : Text}
  {c : EvalResult.Completion} {q : Site} {qs rs : List Site}

def invoke (call : Objects.Calls Unit) (strict : Bool) (arg : Text) :=
  EvalTransfer.perform engine (emit call) true ⟨strict,true⟩ (.primitive (.text arg))

theorem invoke_iff : Trace (invoke call strict text) s c t ↔
    ∃ e, EvalSpacing.Spelling text e ∧ c = .normal e.value ∧ t = e.after strict s := by
  rw [Trace,trace_iff,invoke,EvalTransfer.perform_eq (modeled _)]
  exact EvalSpacing.invoke_iff

def rhs (call : Objects.Calls Unit) (q : Site) : Code Cell V :=
  match q.expected with
  | some s => .done (.primitive (.text s))
  | none => constant call

theorem rhs_eq (call q s) : effect (rhs call q) s = q.rhs.map fun v => (v,s) := by
  rw [rhs,Site.rhs]
  cases q.expected with
  | some => rfl
  | none => rw [EvalSpacing.number_slot]; exact constant_eq ..

def step (call : Objects.Calls Unit) (strict : Bool) (q : Site) : Code Cell Unit :=
  (invoke call strict q.arg).bind fun
  | .normal v => (rhs call q).bind fun other => require (v = other) (.done ())
  | _ => .blocked "unexpected completion"

theorem step_eq (call strict q s) : store (step call strict q) s = EvalSpacing.step strict s q := by
  rw [step,store_bind,invoke,EvalTransfer.perform_eq (modeled _),
    EvalSpacing.step,EvalSpacing.invoke]
  apply continue_eq
  rintro ⟨out,t⟩
  cases out with
  | normal v =>
    dsimp only
    rw [store_bind,rhs_eq]
    cases q.rhs with
    | none => rfl
    | some other =>
      dsimp only [Bind.bind,Option.bind,Option.map]
      rw [store_require];rfl
  | _ => rfl

theorem step_iff : Trace (step call strict q) s () t ↔ EvalSpacing.Passed strict s q t := by
  rw [Trace,store_trace,step_eq,EvalSpacing.step_iff]

def series (call : Objects.Calls Unit) (strict : Bool) := Flow.Series.compile (step call strict)

theorem append : Trace (series call strict (qs ++ rs)) s () t ↔
    ∃ u, Trace (series call strict qs) s () u ∧ Trace (series call strict rs) u () t :=
  Flow.Series.trace_append

theorem series_iff :
    Trace (series call strict qs) s () t ↔ EvalSpacing.Series strict s qs t := by
  induction qs generalizing s with
  | nil =>
    constructor
    · intro ran;cases (done_iff.mp ran).2;exact .done
    · intro ok;cases ok;exact done_iff.mpr ⟨rfl,rfl⟩
  | cons q qs ih =>
    constructor
    · intro ran
      obtain ⟨_,one,rest⟩ := then_iff.mp ran
      exact .step (step_iff.mp one) (ih.mp rest)
    · intro seq
      cases seq with
      | step one rest => exact then_iff.mpr ⟨_,step_iff.mpr one,ih.mpr rest⟩

theorem after (hit : Trace (series call strict qs) s () t) :
    t = if qs.any Site.declares then written strict s else s :=
  (series_iff.mp hit).effects

end JsProof.Test262.EvalSpacingComposition

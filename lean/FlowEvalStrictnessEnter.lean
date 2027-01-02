import FlowEvalStrictnessCounter

/-!
The syntax of the inner string determines which action runs.
The chosen block allocates a local function without installing a
sloppy global alias. Each completed call returns its parsed unit
alongside the value, so callers can validate the shape without
reinterpreting the source.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalStrictnessComposition
open Flow.Linear
open Values (Text)
open GeneratorMeta (V key num str)
open EvalResult (Site)
open AnnexEval (State)
open EvalStrictness (Place)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff globals functions lift_store
    readGlobal readGlobal_eq declare declare_eq overwrite overwrite_eq)
variable {s t u : State} {caller direct strict flag : Bool} {site : Site} {text : Text}
  {v : V} {c : EvalResult.Completion} {pos : Place}


open EvalStrictness (UnitBody engine readBody privateFrame)
open AnnexEvalComposition (choose choose_eq enter enter_eq)
variable {unit : UnitBody}

def localBlock (pos : Place) (flag : Bool) : Code State EvalResult.Completion :=
  (choose pos.form.control).bind fun
  | .f => (enter .undef).bind fun _ => .done (pos.raw flag)
  | .alternate => .blocked "unselected function"

theorem local_eq (pos : Place) (flag : Bool) (s : State) :
    effect (localBlock pos flag) s = EvalStrictness.strictBlock s flag pos := by
  have selected : effect (choose pos.form.control) s = some (.f,s) := by
    rw [choose_eq,← AnnexEval.Form.selected,AnnexEval.selects];rfl
  rw [localBlock,sequence,selected,(EvalStrictness.selected s flag pos).1]
  dsimp only [Option.bind,Bind.bind]
  rw [sequence,enter_eq];rfl

def emit : EvalTransfer.Compiler UnitBody State := fun _ strict unit =>
  match unit.code with
  | .declare pos => insist strict (localBlock pos unit.directive)
  | .assign => assign strict
  | .count first => insist (!strict) (increment first)

theorem modeled : EvalTransfer.Models engine emit := by
  intro direct strict unit s
  change effect _ _ = EvalStrictness.evaluate direct strict unit s
  rw [emit,EvalStrictness.evaluate]
  cases unit.code with
  | declare pos =>
    cases strict with
    | false => rfl
    | true => exact local_eq pos _ _
  | assign => exact assign_eq strict s
  | count first =>
    cases strict with
    | true => rfl
    | false => exact increment_eq first s

theorem private_scope (h : Trace (emit direct strict ⟨flag,.declare pos⟩) s c t) :
    strict = true ∧ t.globals = s.globals ∧ t.locals = s.locals ∧
    AnnexEval.invoke t (privateFrame s).localF = some .undef :=
  EvalStrictness.strict_only (direct := direct) ((modeled _ _ _ _).symm.trans (trace_iff.mp h))

def invoke (site : Site) (text : Text) : Code State (UnitBody × EvalResult.Completion) :=
  fetch (readBody text) fun u =>
    (EvalTransfer.enter emit site (.body u.directive u)).bind fun out => .done (u,out)

theorem invoke_iff :
    Trace (invoke site text) s (unit,c) t ↔
      readBody text = some unit ∧ EvalStrictness.invoke site text s = some (c,t) := by
  rw [invoke]
  cases read : readBody text with
  | none =>
    rw [Trace,trace_iff]
    exact ⟨(fun bad => nomatch bad),fun h => nomatch h.1⟩
  | some body =>
    have dec : engine.parse text = some (.body body.directive body) :=
      GeneratorMeta.repack read rfl
    have bridge : ∀ value u,
        Trace (EvalTransfer.enter emit site (.body body.directive body)) s value u ↔
        EvalStrictness.invoke site text s = some (value,u) := by
      intro value u
      change _ ↔ EvalResult.perform engine true site (.primitive (.text text)) s = _
      rw [← EvalTransfer.perform_eq modeled,← trace_iff,EvalTransfer.perform]
      dsimp only [EvalResult.asText]
      rw [dec]
      exact Iff.rfl
    rw [fetch,bind_iff,Option.some.injEq]
    constructor
    · rintro ⟨value,u,h,out⟩
      obtain ⟨eq,rfl⟩ := done_iff.mp out
      cases eq
      exact ⟨rfl,(bridge _ _).mp h⟩
    · rintro ⟨rfl,ok⟩
      exact ⟨_,_,(bridge _ _).mpr ok,done_iff.mpr ⟨rfl,rfl⟩⟩

theorem body_iff :
    Trace (invoke site text) s (unit,c) t ↔
      readBody text = some unit ∧ ∃ result,
        Trace (emit site.direct (site.strict unit.directive) unit) s result t ∧
        c = EvalResult.transfer result := by
  rw [invoke_iff,EvalStrictness.invoke_iff]
  apply and_congr_right
  intro source
  constructor
  · rintro ⟨v,r,read,_,ran,last⟩
    cases Option.some.inj (read.symm.trans source)
    exact ⟨_,trace_iff.mpr ((modeled _ _ _ _).trans ran),last⟩
  · rintro ⟨r,hit,last⟩
    exact ⟨unit,r,source,EvalStrictness.recovered source,
      (modeled _ _ _ _).symm.trans (trace_iff.mp hit),last⟩

end JsProof.Test262.EvalStrictnessComposition

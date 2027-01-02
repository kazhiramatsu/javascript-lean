import FlowVariableFrameSelect
import FlowVariableFrameFrames
import FlowVariableFrameChoices
import FlowIfChoiceConditional

/-!
All branches construct their own globals from the empty variable
object. The final guard is the profile's successful false test and
uses ordinary if semantics, including UpdateEmpty. Its completion
and the global object are determined for both execution modes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.VariableFrameComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects (Object Key)
open Values (Text)
open GeneratorMeta (V key ascii num flag truth)
open VariableFrame (x y z other stringValue conditional Choices Pair Round Chain Selection)
open FunctionResolutionComposition (fill fill_eq self self_eq accessing)
open EvalObject (put put_eq)
variable {p : VariableFrame.Program} {strict : Bool} {g t : Object} {v : V}

open VariableFrame (lex parse check expected)

def execute (strict : Bool) : VariableFrame.Program → Code Object Unit
  | .choices c => choices c
  | .selection s => selection s
  | .frames f => frames strict f

theorem execute_eq (strict p) :
    store (execute strict p) {} = VariableFrame.execute strict p := by
  cases p with
  | choices c => exact choices_eq c
  | selection s => exact selection_eq s
  | frames f => exact frames_eq strict f

def terminal : Code Object (TryFlow.Result V) :=
  IfChoiceComposition.select .undef truth (.done (.ok (flag false)))
    (.done (.thrown VariableHoist.failure)) (.done (.normal none))

def run (strict : Bool) (p : VariableFrame.Program) :=
  (execute strict p).bind fun _ => terminal

theorem run_eq (strict p) : effect (run strict p) {} = VariableFrame.completion strict p := by
  rw [run,resume,execute_eq,VariableFrame.completion];rfl

theorem run_iff {r} :
    Trace (run strict p) {} r g ↔
      VariableFrame.comparisons p ∧ g = expected p ∧ r = .normal (some .undef) := by
  rw [run,then_iff]
  constructor
  · rintro ⟨t,setup,final⟩
    rw [Trace,store_trace,execute_eq,VariableFrame.execute_iff] at setup
    obtain ⟨same,unchanged⟩ := AnnexEvalComposition.unique final
      (show Trace terminal t (.normal (some .undef)) t from trace_iff.mpr rfl)
    exact ⟨setup.1,unchanged.trans setup.2,same⟩
  · rintro ⟨ok,rfl,rfl⟩
    exact ⟨_,store_trace.mpr ((execute_eq ..).trans
      (VariableFrame.execute_iff.mpr ⟨ok,rfl⟩)),trace_iff.mpr rfl⟩

def Observed (p : VariableFrame.Program) : Prop :=
  ∀ strict, Trace (run strict p) {} (.normal (some .undef)) (expected p)

theorem observed_iff : Observed p ↔ VariableFrame.Observed p := by
  constructor
  · intro ok
    exact ⟨(run_iff.mp (ok false)).1,
      fun strict => (run_eq strict p).symm.trans (trace_iff.mp (ok strict))⟩
  · intro ok strict
    exact trace_iff.mpr ((run_eq ..).trans (ok.2 strict))

theorem check_iff : check p = true ↔ Observed p :=
  VariableFrame.check_iff.trans observed_iff.symm

def Pass (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_iff {strict src} : Pass strict src ↔ VariableFrame.Pass strict src := by
  constructor
  · rintro ⟨ts,p,input,parsed,run⟩; exact ⟨ts,p,input,parsed,observed_iff.mp run⟩
  · rintro ⟨ts,p,input,parsed,run⟩; exact ⟨ts,p,input,parsed,observed_iff.mpr run⟩

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,check_iff.mp ok⟩

theorem replay {strict src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true :=
  VariableFrame.replay (pass_iff.mp ok)

end JsProof.Test262.VariableFrameComposition

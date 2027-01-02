import FlowClassStringCallbackObserve
import FlowClassStringCastInvoke
import Test262StringCast

/-! The conversion registry affects method calls, but does not install a
    custom match or replacement hook. Primitive GetV uses a temporary object. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCast.CastFlow
open Objects
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (World State)
open StringScripts.StringFlow (Code V OutcomeCode fire fires)
open StringCallback.CallFlow (observeResult observe_iff observes_iff)
open Values (Text)
variable {x y : Frame} {out : StringCallback.Trace}

def wrap (v : V) (k : Key) : OutcomeCode V :=
  match v with
  | .primitive d => if StringEdition.supported d then StringSplit.SplitFlow.primitive v k
      else .blocked "unsupported primitive"
  | _ => .blocked "unsupported receiver"

theorem wrap_effect (v k h) : effect (wrap v k) h = primitive h v k := by
  cases v with
  | primitive d =>
    rw [wrap,primitive]
    cases StringEdition.supported d
    · rfl
    exact StringSplit.SplitFlow.primitive_effect _ _ _
  | _ => rfl

def methods (fs : Registry) : Flow.StringProtocol.Methods State :=
  ⟨⟨conversion fs,StringScripts.StringFlow.plain.regexp⟩,wrap⟩

theorem supports (fs) : Flow.StringProtocol.Models (methods fs) (ops fs) := by
  refine ⟨⟨models fs,StringScripts.StringFlow.plain_models.probe⟩,?_⟩
  intro v k h c t
  rw [Flow.Linear.runs_iff]
  exact (wrap_effect v k h) ▸ Iff.rfl

def operand (a : Atom) : ProgramCode V := .read fun x => fetch (a.read x) .done

theorem operand_iff {a v} : Flow.Runs machine (operand a) x v y ↔
    a.read x = some v ∧ y = x := by
  rw [operand,Flow.Runs.read_iff]
  cases a.read x with
  | none => exact ⟨fun no => (by cases no),fun no => (by cases no.1)⟩
  | some _ =>
    exact ⟨fun yes => by cases yes;exact ⟨rfl,rfl⟩,
      fun ⟨eq,same⟩ => by cases eq;cases same;exact .done⟩

end JsProof.Test262.StringCast.CastFlow

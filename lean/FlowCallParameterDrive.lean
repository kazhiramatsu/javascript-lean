import FlowCallParameterIterator
import FlowTryScopeEval

/-!
Parse the inner direct eval and check the actual interval on the path
to the callee. This preflight has no effects. Its binding is installed
by the activation only after obtaining the rest element.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.CallParameterComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open ParameterScope (Store Cell Region parameters variables globals)
open ParameterScopeComposition (dispatch dispatch_eq read read_eq put put_eq assign assign_eq
  resolve resolve_eq invoke invoke_eq deliver deliver_eq save save_eq mapped on_store)
open Values (Datum Text)
open CallParameter (Form Activation Output firstName lastName route initializer seed slot interval)
open CallParameter.Rest (remainder first finalState)
variable {s t : Store} {x y : Activation} {v w : Datum} {form : Form}
  {early request : Bool}
variable {i j : Iter} {out : Output} {outer inner : Datum}

variable {outside code value : Text}

def evaluate (f : Form) (early : Bool) (text : Text) : Code Store Text :=
  (TryScopeComposition.perform false (interval f early) text).bind fun
    | ⟨⟨name,some (.text v)⟩,.caller⟩ => require (name = "x") (.done v)
    | _ => .blocked "eval must bind text in the caller"

theorem evaluate_eq (f early text s) :
    effect (evaluate f early text) s =
      (CallParameter.evaluate f early text).map fun v => (v,s) := by
  rw [evaluate,sequence,TryScopeComposition.perform_eq,CallParameter.evaluate]
  cases ScopeEval.perform false (interval f early) text with
  | none => rfl
  | some plan =>
    obtain ⟨⟨name,source⟩,place⟩ := plan
    cases source with
    | none => cases place <;> rfl
    | some v =>
      cases place <;> cases v <;> try rfl
      dsimp only [Bind.bind,Option.bind,Option.map]
      rw [require_eq]
      cases (guard (name = "x") : Option Unit) <;> rfl

def drive (f : Form) (early : Bool) (outside code : Text) : Code Iter Output :=
  (isolate ({} : Store) (evaluate f early code)).bind fun entry =>
    attempt f early (.text outside) (.text entry.1) f.resume

theorem drive_eq (f early outside code) :
    effect (drive f early outside code) {} =
      (CallParameter.drive f early outside code).map fun r => (r,finalState {}) := by
  rw [drive,sequence,isolate_eq,evaluate_eq,CallParameter.drive]
  cases CallParameter.evaluate f early code with
  | none => rfl
  | some => exact attempt_eq ..

theorem drive_iff :
    Trace (drive form early outside code) {} out j ↔
      CallParameter.drive form early outside code = some out ∧ j = finalState {} := by
  rw [Trace,trace_iff,drive_eq]
  constructor
  · cases CallParameter.drive form early outside code with
    | none => intro no;cases no
    | some => intro yes;cases yes;exact ⟨rfl,rfl⟩
  · rintro ⟨ran,rfl⟩;rw [ran];rfl

theorem effects (ok : Trace (drive form early outside code) {} out j) :
    ∃ value, ScopeEval.Performed false (interval form early) code
        ⟨⟨"x",some (.text value)⟩,.caller⟩ ∧
      out.caller = .text outside ∧ out.param = .text value ∧ out.last = .text value ∧
      j = out.iterator ∧ j.history = [.step true,.step true] := by
  obtain ⟨ran,rfl⟩ := drive_iff.mp ok
  obtain ⟨value,parsed,rfl⟩ := CallParameter.drive_iff.mp ran
  exact ⟨value,CallParameter.eval_scope parsed,rfl,rfl,rfl,rfl,rfl⟩

end JsProof.Test262.CallParameterComposition

import FlowClassCataloguePath
import FlowClassConfirm
import FlowLinearIsolate
import Test262StringUnits

/-! The immutable intrinsic catalogue and the table heap have independent
    address spaces. Resolution runs in the former and returns its actual
    method value to a conversion in the latter. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.StringUnits.UnitFlow
open Values (Text Number)
open GeneratorMeta (V key)
open Objects (Heap ObjectId)
open Objects.Strings.Series (fromCode single addition Sum)
open Objects.Assign (indexKey)
open Flow.Linear (effect sequence machine insist fetch expectTrue Confirms)
open Flow.Linear.Query (Reads)
open AccessorCatalogue (realm callable)

abbrev Code := Flow.Linear.Code (Heap Unit)

def resolve : Code V :=
  (Flow.Linear.isolate realm
    (AccessorCatalogue.PathFlow.obtain 0 (.field "String" "fromCharCode"))).bind fun p =>
      .done p.1

theorem resolved (h) : effect resolve h = some (.object method,h) := by
  have known := (AccessorCatalogue.PathFlow.resolved_iff (t := realm)).mpr ⟨available.1,rfl⟩
  rw [resolve,sequence,Flow.Linear.isolate_eq,Flow.Linear.runs_iff.mp known]
  rfl

def digit (n : Number) : Code Text := fetch (fromCode n) .done

def convertInput : Input → Code Text
  | .code n => insist (decide (n < 65536)) (digit (Number.ofNat n))
  | .text s => fetch (NumericText.toNumber s) digit

theorem convert_effect (x h) : Reads h (convertInput x) (call x) := by
  cases x with
  | code n =>
    rw [convertInput,call,insist,digit]
    by_cases ok : n < 65536
    · rw [decide_eq_true ok,ite_eq_left ok,(single ok).2.2.2]
      rfl
    rw [decide_eq_false ok,ite_eq_right ok]
    rfl
  | text s =>
    rw [convertInput,call]
    exact Reads.fetch fun v => Reads.take _

def invoke (x : Input) : Code Text :=
  resolve.bind fun
    | .object fn => insist (decide (fn = method) && callable fn) (convertInput x)
    | _ => .blocked "expected String.fromCharCode"

theorem invoke_effect (x h) : Reads h (invoke x) (call x) := by
  rw [Reads,invoke,sequence,resolved]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [decide_eq_true (rfl : method = method),available.2.1]
  exact convert_effect x h

theorem invoke_iff {h x v t} : Flow.Runs machine (invoke x) h v t ↔ Invoke x v ∧ t = h := by
  rw [← Flow.VM.execution_iff,← call_iff]
  exact (invoke_effect x h).trace

end JsProof.Test262.StringUnits.UnitFlow

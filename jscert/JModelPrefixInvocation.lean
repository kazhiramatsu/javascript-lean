import JModelPrefixParser
import FlowClassStringConvert

/-!
The string conversion may throw before any radix coercion. parseFloat
ignores the radix, while parseInt uses the state produced by the first
conversion. A blocked approximation policy has no numeric answer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.NumberPrefix
open Test262 Test262.NumericPrefix
open Values (Number Text Datum)
open Objects (Heap)
open Flow (Plan Runs System)
open Flow.ObjectEffect (Code next chain)
open Flow.Effect (Implements)
variable {S Q R : Type} {sys : System (Heap S) Q R} {h t : Heap S}
  {m : Flow.Coercion.Methods S Q R} {ops : Objects.Strings.Ops S} {p : Policy}
  {x r : NumericPrefix.V} {k : NumericPrefix.Op} {out : Objects.Completion Number}

def result (answer : Option Number) : Code S Q R Number :=
  match answer with
  | some n => .done (.normal n)
  | none => .blocked "unsupported numeric prefix"

theorem result_iff (answer : Option Number) :
    Implements sys (result answer) (fun h => answer.map fun n => (.normal n,h)) := by
  cases answer with
  | some => exact Implements.done _
  | none => exact Implements.blocked _

def resume (m : Flow.Coercion.Methods S Q R) (ops : Objects.Strings.Ops S)
    (p : Policy) (k : NumericPrefix.Op) (r : NumericPrefix.V) (s : Text) : Code S Q R Number :=
  match k with
  | .floating => result (parseFloat s)
  | .integer => next (Flow.PatternActions.number m ops r) fun n => result (parseInt p s n)

theorem resumed (ok : Flow.Coercion.Models sys m ops.conversion) (s : Text) :
    Implements sys (resume m ops p k r s) (resumeRead ops p k r s) := by
  cases k with
  | floating => exact result_iff _
  | integer => exact chain (Flow.PatternActions.number_iff ok r) (fun n => result_iff (parseInt p s n))

def invokePlan (m : Flow.Coercion.Methods S Q R) (ops : Objects.Strings.Ops S) (p : Policy)
    (k : NumericPrefix.Op) (x r : NumericPrefix.V) : Code S Q R Number :=
  next (Flow.PatternActions.text m ops x) (resume m ops p k r)

theorem implements (ok : Flow.Coercion.Models sys m ops.conversion) :
    Implements sys (invokePlan m ops p k x r) (fun h => NumericPrefix.run ops p k h x r) :=
  chain (Flow.PatternActions.text_iff ok x) (resumed ok)

theorem executed (ok : Flow.Coercion.Models sys m ops.conversion) :
    Runs sys (invokePlan m ops p k x r) h out t ↔ Invoked ops p k h x r (out,t) :=
  (implements ok).trans invoked_iff

theorem independent (ok : Flow.Coercion.Models sys m ops.conversion)
    (run : Runs sys (invokePlan m ops NumericPrefix.reject k x r) h out t) (other : Policy) :
    Runs sys (invokePlan m ops other k x r) h out t :=
  (executed ok).mpr (Invoked.every ((executed ok).mp run) other)

end JsProof.JSCert.Registered.NumberPrefix

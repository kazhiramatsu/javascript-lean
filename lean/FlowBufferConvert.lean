import FlowClassToPrimitiveExotic
import FlowLinearSnapshot
import ObjectStringConversion

/-!
Use the existing ordinary and exotic primitive-conversion plans and
only then apply the primitive codec. The operations are parameters,
so the ordering is valid across distinct callback and getter heaps.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BufferConversion
open Objects Flow.Linear
open Flow.Coercion (Methods Models)
variable {S A Q R : Type} {ops : Objects.Strings.Ops S} {m : Methods S Q R}
  {sys : Flow.System (Heap S) Q R}


def convert (m : Methods S Q R) (slot : SymbolId) (hint : Conversion.Hint)
    (finish : Objects.Value → Option (Objects.Completion A)) (v : Objects.Value) :
    Flow.ObjectEffect.Code S Q R A :=
  Flow.ObjectEffect.next (Flow.Coercion.run m slot (some hint) v) fun primitive =>
    Flow.ObjectEffect.lift (fun h => (finish primitive).map (fun reply => (reply,h)))

theorem convert_iff (valid : Models sys m ops.conversion) (hint : Conversion.Hint)
    (finish : Objects.Value → Option (Objects.Completion A)) (v : Objects.Value) :
    Flow.Effect.Implements sys (convert m ops.toPrimitive hint finish v)
      (fun h => Objects.Strings.coerce ops h v hint finish) := by
  exact Flow.ObjectEffect.chain (Flow.Coercion.run_iff valid ops.toPrimitive (some hint) v)
    (fun primitive => Flow.ObjectEffect.atomic
      (fun h => (finish primitive).map fun reply => (reply,h)))

theorem converted (valid : Models sys m ops.conversion) {hint : Conversion.Hint}
    {finish : Objects.Value → Option (Objects.Completion A)} {v : Objects.Value}
    {s t : Heap S} {reply : Objects.Completion A} :
    Flow.Runs sys (convert m ops.toPrimitive hint finish v) s reply t ↔
      Objects.Strings.Coerced ops s v hint finish (reply,t) :=
  (convert_iff valid hint finish v).trans Objects.Strings.coerce_iff

def numeric (m : Methods S Q R) (ops : Objects.Strings.Ops S) (v : Objects.Value) :=
  convert m ops.toPrimitive .number ops.codec.asNumber v

theorem numeric_eq {m : Methods S Empty Empty}
    (valid : Models machine m ops.conversion) (v : Objects.Value) (h : Heap S) :
    effect (numeric m ops v) h = Objects.Strings.toNumber ops h v :=
  implementation_eq (convert_iff valid .number ops.codec.asNumber v) h

end JsProof.Test262.BufferConversion

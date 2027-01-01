import FlowClassToPrimitiveExotic
import ObjectStringConversion

/-! Keep ToPrimitive, its property reads and calls, and the codec step
    separate. A missing codec entry has no result. An abrupt conversion
    exits on the heap returned by that conversion. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.PatternActions
open Objects
open Values (Text Number)
open ObjectEffect (Code next chain)
open Effect (Implements)
variable {S Q R : Type} {sys : System (Heap S) Q R}

variable {m : Coercion.Methods S Q R} {ops : Strings.Ops S} {A : Type}

def codec (decode : Objects.Value → Option (Objects.Completion A)) (v : Objects.Value) :
    Code S Q R A :=
  match decode v with
  | none => .blocked "unsupported primitive conversion"
  | some out => .done out

theorem codec_iff (decode : Objects.Value → Option (Objects.Completion A)) (v) :
    Implements sys (codec decode v) (fun h => (decode v).map fun out => (out,h)) := by
  intro h out t
  rw [codec]
  cases decode v with
  | none => exact Implements.blocked _
  | some value => exact Implements.done value

def convert (m : Coercion.Methods S Q R) (ops : Strings.Ops S)
    (hint : Conversion.Hint) (decode : Objects.Value → Option (Objects.Completion A))
    (v : Objects.Value) : Code S Q R A :=
  next (Coercion.run m ops.toPrimitive (some hint) v) (codec decode)

theorem convert_iff (ok : Coercion.Models sys m ops.conversion) (hint)
    (decode : Objects.Value → Option (Objects.Completion A)) (v) :
    Implements sys (convert m ops hint decode v) (fun h => Strings.coerce ops h v hint decode) :=
  chain (Coercion.run_iff ok ops.toPrimitive (some hint) v) (fun x => codec_iff decode x)

def text (m : Coercion.Methods S Q R) (ops : Strings.Ops S) (v : Objects.Value) :=
  convert m ops .string ops.codec.asText v

theorem text_iff (ok : Coercion.Models sys m ops.conversion) (v) :
    Implements sys (text m ops v) (fun h => Strings.toText ops h v) :=
  convert_iff ok .string ops.codec.asText v

def number (m : Coercion.Methods S Q R) (ops : Strings.Ops S) (v : Objects.Value) :=
  convert m ops .number ops.codec.asNumber v

theorem number_iff (ok : Coercion.Models sys m ops.conversion) (v) :
    Implements sys (number m ops v) (fun h => Strings.toNumber ops h v) :=
  convert_iff ok .number ops.codec.asNumber v

theorem coerced (ok : Coercion.Models sys m ops.conversion) {hint}
    {decode : Objects.Value → Option (Objects.Completion A)} {v h out t} :
    Runs sys (convert m ops hint decode v) h out t ↔
      Strings.Coerced ops h v hint decode (out,t) :=
  (convert_iff ok hint decode v).trans Strings.coerce_iff

end JsProof.Flow.PatternActions

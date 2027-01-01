import FlowClassToPrimitive
import ObjectExoticPrimitive

/-! The well-known symbol lookup always precedes ordinary conversion.
    An absent method permits fallback. A non-callable exotic method
    or an object returned from one raises TypeError. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Coercion
open Objects (Heap ObjectId Key Outcome SymbolId)
open Objects.Conversion (Operations Hint candidate finish)
open ObjectEffect (Code lift atomic chain next)
open Effect (Implements)
variable {S Q R : Type} {sys : System (Heap S) Q R}
open Objects.Conversion.Exotic (argument absent conclude)
variable {m : Methods S Q R} {ops : Operations S}

def fromObject (m : Methods S Q R) (sym : SymbolId) (id : ObjectId) (hint : Option Hint) :
    Code S Q R Objects.Value :=
  next (m.get id (.symbol sym)) fun fn =>
    if absent fn then ordinary m id (hint.getD .number)
    else .read fun h =>
      if m.callable h fn then transform (m.call fn (.object id) [argument hint]) conclude
      else .done .typeError

theorem fromObject_iff (ok : Models sys m ops) (sym id hint) :
    Implements sys (fromObject m sym id hint)
      (fun h => Objects.Conversion.Exotic.fromObject ops sym h id hint) := by
  unfold fromObject Objects.Conversion.Exotic.fromObject
  apply chain (ok.get id (.symbol sym))
  intro fn
  cases absent fn with
  | true => exact ordinary_iff ok id (hint.getD .number)
  | false =>
    intro h out t
    change Runs sys (.read _) h out t ↔
      (if ops.callable h fn then (ops.call h fn (.object id) [argument hint]).map conclude
        else some (.typeError,h)) = some (out,t)
    rw [Runs.read_iff,ok.callable]
    cases ops.callable h fn
    · exact Implements.done (Objects.Completion.typeError : Objects.Completion Objects.Value)
    · exact ObjectEffect.map (ok.call fn (.object id) [argument hint]) conclude

def run (m : Methods S Q R) (sym : SymbolId) (hint : Option Hint) :
    Objects.Value → Code S Q R Objects.Value
  | .object id => fromObject m sym id hint
  | v => .done (.normal v)

theorem run_iff (ok : Models sys m ops) (sym hint v) :
    Implements sys (run m sym hint v)
      (fun h => Objects.Conversion.Exotic.run ops sym h hint v) := by
  cases v with
  | object id => exact fromObject_iff ok sym id hint
  | _ => exact Implements.done _

theorem converts (ok : Models sys m ops) {sym hint v s t out} :
    Runs sys (run m sym hint v) s out t ↔
      Objects.Conversion.Exotic.Converts ops sym s hint v (out,t) :=
  (run_iff ok sym hint v).trans Objects.Conversion.Exotic.run_iff

end JsProof.Flow.Coercion

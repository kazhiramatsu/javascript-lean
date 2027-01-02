import FlowLinearQuery
import FlowDataViewEvents
import Test262TypedImmutableDefineJSON

/-! Encode propertyHelper's supported JSON atoms. Its replacer
distinguishes positive and negative zero via their reciprocals. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ImmutableDefineFlow
open Flow.Linear (Code fetch)
open Flow.Linear.Query (eval)
open DataViewFlow (Trace)
open TypedImmutableDefine (Emitted Members Safe)
open Values (Number Text)
open Objects (Descriptor Object Key)
open Assignments (ascii)
variable {v : Objects.Value} {xs : List Key} {o : Object} {u : Text}
open Compound.ArithmeticNumber (run)

def zeroToken (n : Number) : Code Unit Text :=
  if n.strictEqual .posZero then
    fetch (run (.ofNat 1) n .div) fun reciprocal =>
      if reciprocal = .negInfinity then .done [34,45,48,34]
      else fetch (NumberText.render n) .done
  else .blocked "nonzero number"

def token : Objects.Value → Code Unit Text
  | .primitive (.flag b) => .done (ascii (if b then "true" else "false"))
  | .primitive (.big z) => .done ([34] ++ BigIntRadix.render 10 z ++ [110,34])
  | .primitive (.number n) => zeroToken n
  | .primitive (.text [a]) => if 48 ≤ a ∧ a ≤ 57 then .done [34,a,34] else .blocked "digit"
  | _ => .blocked "unsupported JSON atom"

theorem token_eval (valid : Emitted v u) : eval (token v) = some u := by
  cases valid with
  | flag => rfl
  | zero equal reciprocal rendered =>
    change eval (zeroToken .posZero) = _
    rw [zeroToken,ite_eq_left equal,Flow.Linear.Query.lookup,reciprocal]
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [ite_eq_right (by decide),Flow.Linear.Query.read,rendered]
  | negative equal reciprocal =>
    change eval (zeroToken .negZero) = _
    rw [zeroToken,ite_eq_left equal,Flow.Linear.Query.lookup,reciprocal]
    rfl
  | big spells =>
    rw [← (BigIntRadix.render_iff ⟨by decide,by decide⟩).mpr spells]
    rfl
  | digit lo hi =>
    rw [token,ite_eq_left ⟨lo,hi⟩]
    rfl

end JsProof.Test262.ImmutableDefineFlow

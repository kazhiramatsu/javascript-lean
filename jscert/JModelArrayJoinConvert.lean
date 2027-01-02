import FlowClassJoinNumber
import Test262Join

/-! Converting an ordinary object first tries the string-preferred
coercion protocol. Boxed primitives and intrinsic tags do not call
those hooks. A failed primitive print cannot fabricate an empty string. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayJoinVM
open Objects Test262
open Flow (Runs)
open Flow.Linear (machine effect fetch sequence effect_of_implements)
open Flow.Linear.Gate (receiving)
open Flow.Linear.Query (Reads)
open Flow.ObjectEffect (next chain)
open Test262.JoinScripts (Realm V Printer Render Method)
open Test262.JoinScripts.JoinFlow (Code ResultCode)
open Values (Text)
variable {h t u : Realm} {i : ObjectId}

open Test262.JoinScripts (ordinary pureText renderObject wrapper tag)
open Test262.SearchEffects.HookFlow (coercion coerces)

def primitive (print : Printer) : V → ResultCode Text
  | .object _ => .blocked "expected primitive conversion result"
  | .symbol _ => .done .typeError
  | .primitive (.number n) => fetch (print n) fun s => .done (.normal s)
  | v => fetch (CallbackScripts.stringPart v) fun s => .done (.normal s)

theorem primitive_effect (print v h) : effect (primitive print v) h = pureText print h v := by
  cases v with
  | object | symbol => rfl
  | primitive d =>
    cases d <;> dsimp only [primitive,pureText] <;> exact Reads.visit fun _ => rfl

theorem numeric {n : Values.Number} {s : Text}
    (seen : Runs machine (primitive NumberText.render (.primitive (.number n))) h (.normal s) t) :
    h = t ∧ NumberText.spelling n = s ∧ NumericText.toNumber s = some (NumberText.canonical n) := by
  rw [Flow.Linear.runs_iff,primitive_effect] at seen
  exact JoinScripts.print_roundtrip seen

def nonArray (print : Printer) (i : Nat) : ResultCode Text :=
  .read fun h =>
    if ordinary h i then
      next (Flow.Coercion.ordinary coercion i .string) (primitive print)
    else if i == SearchScripts.Intrinsic.math.id || i == SearchScripts.Intrinsic.json.id then
      primitive print (tag h (.object i))
    else fetch (wrapper h i) fun d => primitive print (.primitive d)

theorem object_effect (print i h) :
    effect (nonArray print i) h = renderObject print h i := by
  rw [nonArray,effect,renderObject]
  cases ordinary h i with
  | false =>
    rw [ite_eq_right Bool.false_ne_true,ite_eq_right Bool.false_ne_true]
    cases i == SearchScripts.Intrinsic.math.id || i == SearchScripts.Intrinsic.json.id with
    | true => rw [ite_eq_left rfl,ite_eq_left rfl,primitive_effect]
    | false => exact Reads.visit fun d => primitive_effect print (.primitive d) h
  | true =>
    rw [ite_eq_left rfl,ite_eq_left rfl,Flow.ObjectEffect.next]
    apply receiving (effect_of_implements (Flow.Coercion.ordinary_iff coerces i .string) h)
    intro out t
    cases out with
    | normal v => exact primitive_effect print v t
    | _ => rfl

end JsProof.JSCert.Registered.ArrayJoinVM

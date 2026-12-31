import Test262FunctionMembershipTests

/-! Each successful comparison has a witness for its specific observable operation, including mutable lexical state for the first custom hook. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionMembership
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open GeneratorMeta (unpack repack)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight truth tag Picked ordinary hooks readAt)

theorem validated {x : Test} (ok : x.check = true) : x.Valid := by
  cases x with
  | define s => exact effects ok
  | userHook a b =>
    have eq : a = b := of_decide_eq_true ok
    subst b
    exact (overridden _ _).2.2
  | construct _ _ => exact checkedNew ok
  | primitives _ => exact limits ok
  | directCall p => exact applied (of_decide_eq_true ok)
  | bindings a b c =>
    have eq : (a,b,c) = (true,true,true) := of_decide_eq_true ok
    cases eq
    exact wrapped_calls
  | configurable x =>
    have eq : x = false := of_decide_eq_true ok
    subst x
    exact ⟨methods.1,methods.2.2.2⟩
  | invalidProxy _ => exact ⟨ok,Handler.rejected⟩

end JsProof.Test262.FunctionMembership

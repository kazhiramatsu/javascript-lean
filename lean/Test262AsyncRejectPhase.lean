import Test262AsyncRejectLayer
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncReject
open Async (Outcome)

inductive Forward : Layer → Outcome → Outcome → Prop where
  | yielding {e} : Forward .yieldValue (.rejected e) (.rejected e)
  | inner {e} : Forward .inner (.rejected e) (.rejected e)
  | adapter {e out} : close e = some out → Forward .bridge (.rejected e) out
  | delegated {e} : Forward (.outer .delegate) (.rejected e) (.rejected e)
  | loop {e} : Forward (.outer .loop) (.rejected e) (.rejected e)

theorem forward_iff (layer : Layer) (e : Async.Value) (out : Outcome) :
    Forward layer (.rejected e) out ↔ out = .rejected e := by
  constructor
  · intro h
    cases h with
    | adapter ran => rw [close_preserves] at ran; exact (Option.some.inj ran).symm
    | _ => rfl
  · rintro rfl
    cases layer with
    | yieldValue => exact .yielding
    | inner => exact .inner
    | bridge => exact .adapter (close_preserves _)
    | outer u => cases u; exact .delegated; exact .loop

/-- The endpoint of each failing step must be the input of its successor. -/
inductive Chain : Nat → List Link → Nat → Prop where
  | endAt {i} : Chain i [] i
  | more {k : Link} {xs j} : Chain k.output xs j → Chain k.input (k::xs) j

end JsProof.Test262.AsyncReject

import Test262FunctionProxyMetadataAction

/-! The shared variable bound is overwritten before any use in the ordinary section. This transfer is enforced even when the independent script suffix is omitted. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionProxyMetadata
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.BoundMetadata (Slot)
open BoundProperties (lengthKey nameKey)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight)

def independent : List Action → Bool
  | [] => true
  | .rebind::_ => true
  | .assertion true .. :: _ => false
  | _::as => independent as

inductive Independent : List Action → Prop where
  | empty : Independent []
  | replaced : Independent (.rebind::as)
  | target : Independent as → Independent (.assertion false k v::as)
  | edit : Independent as → Independent (.edit k v::as)
  | fresh : Independent as → Independent (.renew::as)

theorem separated {as} (ok : independent as = true) : Independent as := by
  induction as with
  | nil => exact .empty
  | cons a as ih =>
    cases a with
    | renew => exact .fresh (ih ok)
    | rebind => exact .replaced
    | edit => exact .edit (ih ok)
    | assertion b _ _ =>
      cases b with
      | false => exact .target (ih ok)
      | true => cases ok

end JsProof.Test262.FunctionProxyMetadata

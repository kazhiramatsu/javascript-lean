import Test262IntlLocaleLengthRead
import Test262IntlLocaleLengthPoison
import Test262IntlLocaleLengthSymbol

/-!
Exact helper separation. The compareArray assertion is proved from
reads of the actual mutated array after the successful constructor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLocaleLength
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii)
open Assign (indexKey)

def verify (helper : Bool) : Program → Bool
  | .getter | .conversions => !helper
  | .boxed a b => decide (helper = true ∧ a = ascii "length" ∧ b = ascii "0")

def Passed (helper : Bool) : Program → Prop
  | .getter => helper = false ∧ Direct.Checked
  | .conversions => helper = false ∧ Updates.Checked
  | .boxed a b => helper = true ∧ Box.Resolved ∧
    Get Box.reject Box.complete Box.listId (indexKey 0) (.object Box.listId) 1
      (.normal (.primitive (.text a)),Box.complete) ∧
    Get Box.reject Box.complete Box.listId (indexKey 1) (.object Box.listId) 1
      (.normal (.primitive (.text b)),Box.complete)

theorem verified {p helper} (yes : verify helper p = true) : Passed helper p := by
  cases p with
  | getter => cases helper with
    | true => cases yes
    | false => exact ⟨rfl,Direct.checked⟩
  | conversions => cases helper with
    | true => cases yes
    | false => exact ⟨rfl,Updates.checked⟩
  | boxed a b =>
    obtain ⟨h,rfl,rfl⟩ := of_decide_eq_true yes
    exact ⟨h,Box.resolved,Box.callsMade.labels⟩

end JsProof.Test262.IntlLocaleLength

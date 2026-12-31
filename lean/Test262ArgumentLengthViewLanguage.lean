import Test262ArgumentLengthViewJoin

/-! Intl Number.prototype.toLocaleString for numeric 1 is a host input. For one element its result is independent of the locale separator. Other argument values are deliberately outside the callback's domain. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentLengthView
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme)
open Assign (indexKey lengthKey)
open FunctionDispatch.Effects (PrefixReads Measured Collected provide collected_iff)
open ArgumentScripts (withMethods calleeKey)

def localized (one : Text) : TypedArrays.Locale.Ops Unit where
  base := ops
  invoke h v args := do
    guard (v = num 1 ∧ args = [.undef,.undef])
    return (.normal (.primitive (.text one)),h)
  text := nativeText

theorem locale (strict y sep) (one : Text) (room : one.length ≤ 9007199254740991) :
    let h := heap (shortened strict y)
    ArrayLocale.Ran (localized one) h (.object subject) sep [.undef,.undef]
      (.normal one,h) 1 := by
  let h := heap (shortened strict y)
  let active := (localized one).adapt [.undef,.undef]
  refine ArrayLocale.from_pieces (t:=h) (parts:=[one]) ?_ ?_ room
  · have sized : active.base.get h subject lengthKey = some (.normal (num 1),h) :=
      fetched.mpr (observed ..)
    rw [ArrayJoin.length_read sized]
    rfl
  · have head : getFrom (shortened strict y) (indexKey 0) (num 1) :=
      readIndex strict [num 1,y] 1 0 (show 2 ≤ Arrays.maxLength from by decide) (by decide)
    exact .more (fetched.mpr head) rfl .done

end JsProof.Test262.ArgumentLengthView

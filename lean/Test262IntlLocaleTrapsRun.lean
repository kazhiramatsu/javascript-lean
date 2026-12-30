import Test262IntlLocaleTrapsRead
import ObjectIntlLocaleTrapsHas
import ObjectIntlLocaleTrapsAppend
import ObjectIntlEmptyOptionsFresh
import Test262IntlLegacyRealm

/-!
Observe all successful setup steps and the exact sequence of proxy
callbacks. The NumberFormat instance itself is never subsequently read.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLocaleTraps
open Values Objects


open Intl.LocaleTraps
open Intl.Canonical.Effect (Log Memory)
open Assign (indexKey lengthKey)

def expected : Program → List Objects.Value
  | .read => [lengthKey,indexKey 1,indexKey 3,indexKey 5,indexKey 7].map keyValue
  | .has => labels.map Intl.Locales.text

def verify (p : Program) := decide (output p = expected p)

structure Passed (p : Program) : Prop where
  ready : IntlLegacy.Ready .number
  actual : run (initial p) = some (tags,memory p (path p))
  steps : Visited p 8 0 [] (length p) tags (path p)
  bound : get (initial p) lengthKey =
    some (.normal (ArrayCallback.indexValue 8),memory p (length p))
  pushed : Appends p [] (output p) (traceHeap p)
  received : output p = expected p
  options : Intl.EmptyOptions.Clean .number (memory p (path p))
  assertions : match p with
    | .read => GetResults
    | .has => HasResults

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  refine ⟨IntlLegacy.ready _,executes _,walked _,measured _,?_,of_decide_eq_true ok,
    Intl.EmptyOptions.clean (by intro h;cases h) _,?_⟩
  · cases p with
    | read => exact pushReads
    | has => exact pushHas
  cases p with
  | read => exact getResults
  | has => exact hasResults
end JsProof.Test262.IntlLocaleTraps

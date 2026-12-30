import Test262IntlLocaleErrorsRead
import Test262IntlLocaleErrorsRows
import Test262IntlRejectSite

/-!
ECMA-402 §§9.2.1, 9.2.8, 13, 14, 18 and 19. Constructor entry
and static supportedLocalesOf both lead into CanonicalizeLocaleList.
Its abrupt result precedes all GetOption, filtering and default-locale
selection. Row effects and service lookup use disjoint heap projections.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLocaleErrors
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Intl.Locales (Fails)
open IntlConstruction (ctor)
open IntlReject (Exposed Available)
open Intl.Options (Site)

def admitted : Intl.Service → Bool
  | .duration | .list | .relative | .segmenter => true
  | _ => false

def verify (p : Program) := admitted p.site.owner && IntlReject.available p.site

abbrev Entry (s : Site) (v : V) : Prop :=
  ∀ (B : Type) (h : Store)
    (k : ObjectId → V → List V → Store → Option (Outcome Unit B)),
    Intl.invoke s.owner ctor (some ctor) .undef [v] h k = k ctor .undef [v] h

inductive Aborted (s : Site) (r : Row) : Prop where
  | create : s.supportedLocales = false → Available s →
      Entry s r.arg.value → Fails r.arg r.expected → Aborted s r
  | supported : s.supportedLocales = true → Exposed s.owner →
      Fails r.arg r.expected → Aborted s r

structure Passed (p : Program) : Prop where
  owner : admitted p.site.owner = true
  site : Available p.site
  rows : ∀ fraction, All fraction
  rejected : ∀ fraction, ∀ r ∈ IntlLocaleErrors.rows fraction, Aborted p.site r

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true] at ok
  have service := IntlReject.present ok.2
  refine ⟨ok.1,service,allRows,?_⟩
  intro fraction row included
  have good := Intl.Locales.Input.checked ((Values.checked_all _ _).mp (checked fraction) row included)
  cases same : p.site.supportedLocales with
  | false => exact .create same service (fun _ _ k => Intl.invoked k) good
  | true => exact .supported same (service.method same) good

end JsProof.Test262.IntlLocaleErrors

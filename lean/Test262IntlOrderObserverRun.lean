import Test262IntlOrderObserverRead
import Test262IntlConstructionRealm

/-!
The PluralRules schedule belongs to a distinct engine route.
NumberFormat, PluralRules and DurationFormat accept missing options
in this fragment. Only the specified DateTimeFormat components can
supply non-default values.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlOrderObserver
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Objects.Intl (Service)
open IntlConstruction (initial selected bound Selected)

def supported (plural : Bool) (p : Program) :=
  match p.service with
  | .plural => plural && p.bag.isEmpty
  | .dateTime => !plural
  | .duration | .number => !plural && p.bag.isEmpty
  | _ => false

def verify (plural : Bool) (p : Program) :=
  supported plural p && bound p.service (initial p.service) &&
    Intl.Options.Observer.check p.service p.bag p.expected

structure Passed (plural : Bool) (p : Program) : Prop where
  route : supported plural p = true
  service : Selected p.service (initial p.service)
  observed : Intl.Options.Observer.Observed p.service p.bag p.expected

theorem verified {plural p} (ok : verify plural p = true) : Passed plural p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true] at ok
  exact ⟨ok.1.1,selected ok.1.2,Intl.Options.Observer.checked ok.2⟩
end JsProof.Test262.IntlOrderObserver

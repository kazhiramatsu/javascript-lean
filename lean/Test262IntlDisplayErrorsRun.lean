import ObjectIntlRequired
import ObjectIntlArraySequence
import Test262IntlConstructionRealm
import Test262IntlDisplayErrorsRead

/-!
The final call in each Script converts the dense array. In the
assignment form the prior updates and exception handling share the
same option object. All user-visible conversions preserve that object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDisplayErrors
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Intl.Options (Getter field)
open Intl.Options.Vector (valid Observed chain)
open Intl.Options.Required (Prefix prior)
open IntlConstruction (initial bound Selected selected)

def Program.property (p : Program) : Getter := ⟨field p.name,true,p.seed⟩

def verify (p : Program) :=
  bound .display (initial .display) && valid p.property p.prior p.final

structure Passed (p : Program) : Prop where
  service : Selected .display (initial .display)
  before : p.missing = true → Prefix
  after : Observed p.property (!p.reuse) p.prior p.final

theorem verified {p} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true] at ok
  exact ⟨selected ok.1,fun _ => prior,chain ok.2 _⟩

end JsProof.Test262.IntlDisplayErrors

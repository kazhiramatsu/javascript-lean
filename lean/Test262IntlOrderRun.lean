import Test262IntlOrderRead
import Test262IntlConstructionRealm
import Test262SymbolIdentity

/-!
Each observed call must finish with the indicated completion and complete log.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlOrder
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Intl.Options.Order (Answer)
open IntlConstruction (bound Selected initial selected)

def verify (p : Program) :=
  bound p.service (initial p.service) && !p.trials.isEmpty &&
    p.trials.all (Intl.Options.Order.check p.service Symbols.Constant.toPrimitive.id)

structure Passed (p : Program) : Prop where
  selectedService : Selected p.service (initial p.service)
  exercised : p.trials.isEmpty = false
  observed : ∀ trial ∈ p.trials, Answer p.service Symbols.Constant.toPrimitive.id trial

theorem verified {p} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true',Values.checked_all] at ok
  exact ⟨selected ok.1.1,ok.1.2,fun t mem => Intl.Options.Order.checked (ok.2 t mem)⟩

end JsProof.Test262.IntlOrder

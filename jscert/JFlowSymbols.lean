import FlowSpecs
import Test262SymbolIdentity

/-!
The program verifier needs three entries from the full Test262 symbol
table. Check their numeric identities, source spelling and reverse lookup
without pulling the whole intrinsic registry into each user proof.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.FlowBridge
open Flow Test262.Symbols

def standard : WellKnown → Constant
  | .hasInstance => .hasInstance
  | .toPrimitive => .toPrimitive
  | .toStringTag => .toStringTag

theorem symbol_table (w : WellKnown) :
    w.id = (standard w).id ∧ w.name = (standard w).name ∧
      decode w.id = some (standard w) ∧ Test262.Symbols.lookup w.name = some (standard w) := by
  cases w <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem method_description (kind : MethodKind) (w : WellKnown) :
    Closure.displayName kind w.identity = some
      (ascii ((match kind with
        | .plain => "" | .getter => "get " | .setter => "set ") ++
          "[Symbol." ++ (standard w).name ++ "]")) := by
  cases kind <;> cases w <;> rfl

theorem key_identity (m : Module) (w : WellKnown) :
    Act.toKey m (Module.fixedValue m (.symbol w)) =
      Act.pure (.symbol (standard w).id) := by
  cases w <;> rfl

theorem fresh_symbol (w : WellKnown) (id : Nat) (newId : firstFree ≤ id) :
    w.identity ≠ .symbol id := by
  intro eq
  have same : w.id = id := Objects.Key.symbol.inj eq
  exact Nat.not_lt_of_ge newId (same ▸ ((symbol_table w).1.symm ▸ below (standard w)))

end JsProof.JSCert.FlowBridge

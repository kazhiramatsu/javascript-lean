import Test262SymbolRegistry

/-! A nonempty prior pool containing both a key and private symbols. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Symbols.Examples

def previous : Pool := [.prior 8, .registered [120], .prior 7]

theorem admissible : Earlier previous :=
  ⟨.add (.add (.add .empty rfl) rfl) rfl,fun _ _ => rfl⟩

def operations : Journal :=
  [.intern [120],.create (some [120]),.intern [121],.intern [120]]

theorem retained :
    replay previous operations =
      .localId 2 (some [120]) :: .registered [121] :: previous := rfl

theorem lookup :
    keyFor (replay previous operations) 14 = some [120] ∧
    keyFor (replay previous operations) 16 = some [121] ∧
    keyFor (replay previous operations) 17 = none ∧
    description (replay previous operations) 17 = some [120] :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem interpretation : Interprets previous operations := interprets admissible operations

end JsProof.Test262.Symbols.Examples

#print axioms JsProof.Test262.Symbols.Examples.admissible
#print axioms JsProof.Test262.Symbols.Examples.retained
#print axioms JsProof.Test262.Symbols.Examples.lookup
#print axioms JsProof.Test262.Symbols.Examples.interpretation

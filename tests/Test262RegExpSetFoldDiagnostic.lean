import Test262RegExpSetFold

/-! These theorems describe the boundary between the ECMA-262 (2025)
rule and two alternative predicates on the accepted alphabet. They
make no assumption that a particular implementation uses a predicate.
The separate observer records the actual engine booleans. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpSetFold.Diagnostic

def outside (c : Nat) := c = 0x017f ∨ c = 0x212a

theorem alphabet (ok : Allowed c) :
    has true c .ascii ≠ has false c .ascii ↔ outside c := by
  constructor
  · intro diff
    rcases ok with old|rfl|rfl
    · rcases old with inside|other
      · have prior : RegExpFold.Allowed c := .inl inside
        have folds := RegExpFold.folded_ascii prior
        rw [← unchanged_ascii prior] at folds
        change decide (simple c < 128) ≠ decide (c < 128) at diff
        rw [decide_eq_true inside,decide_eq_true folds] at diff
        exact False.elim (diff rfl)
      · exact other
    · exact False.elim (diff rfl)
    · exact False.elim (diff rfl)
  · rintro (rfl|rfl) <;> decide

theorem positive_and_negative (gap : outside c) :
    (Atom.property .ascii false).accepts true [c] = true ∧
    (Atom.property .ascii true).accepts true [c] = false ∧
    (Rule.mk (.one (.property .ascii false)) true false true).accepts [c] = false ∧
    has false c .ascii = false := by
  rcases gap with rfl|rfl <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem singleton (same : simple a = simple c) (diff : simple a ≠ c) :
    (Atom.word [a]).accepts true [c] = true ∧
    (Atom.word [simple a]).accepts false [c] = false := by
  constructor
  · change decide ([simple a] = [simple c]) = true
    rw [same];exact decide_eq_true rfl
  · change decide ([simple a] = [c]) = false
    exact decide_eq_false (fun h => diff (List.cons.inj h).1)

theorem single_A :
    (Atom.word [97]).accepts true [65] = true ∧
    (Atom.word [simple 97]).accepts false [65] = false :=
  singleton rfl (by decide)

theorem intersection_K :
    (Expr.both (.property .ascii false) (.word [0x212a])).has true [75] = true ∧
    (Expr.both (.property .ascii false) (.word [simple 0x212a])).has false [75] = false :=
  ⟨rfl,rfl⟩

end JsProof.Objects.RegExpSetFold.Diagnostic

#print axioms JsProof.Objects.RegExpSetFold.Diagnostic.alphabet
#print axioms JsProof.Objects.RegExpSetFold.Diagnostic.positive_and_negative
#print axioms JsProof.Objects.RegExpSetFold.Diagnostic.singleton
#print axioms JsProof.Objects.RegExpSetFold.Diagnostic.single_A
#print axioms JsProof.Objects.RegExpSetFold.Diagnostic.intersection_K

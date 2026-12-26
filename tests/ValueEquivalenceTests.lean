import ValueComplete

/- Regressions for the finite projection certificate and its limits. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 2048
set_option maxRecDepth 4096

namespace JsProof.Values.EquivalenceTests

theorem singleton_arguments :
    normalizeProjection .nan .arg = .fixed (.number .nan) ∧
    normalizeProjection (.zero false) .arg = .fixed (.number Number.posZero) ∧
    normalizeProjection (.zero true) .arg = .fixed (.number Number.negZero) ∧
    normalizeProjection (.big false) .arg = .fixed (.big 0) ∧
    normalizeProjection (.text 0) .arg = .fixed (.text []) ∧
    normalizeProjection (.flag false) .arg = .fixed (.flag false) ∧
    normalizeProjection .null .arg = .fixed .null := by decide +kernel

theorem text_aliases :
    normalizeProjection (.text 1) (.unit 0) = .arg ∧
    normalizeProjection (.text 2) (.unit 0) = .unit 0 ∧
    normalizeProjection (.text 7) (.unit 7) = .fixed .undef ∧
    normalizeProjection (.text 8) (.unit 7) = .unit 7 ∧
    normalizeProjection (.text 7) .length = .fixed (.number (Number.ofNat 7)) ∧
    normalizeProjection (.text 8) .length = .length ∧
    normalizeProjection (.num true) .length = .fixed .undef := by decide +kernel

theorem samples_count : shapes.length = 20 ∧ candidates.length = 31 := by decide +kernel

-- Length nine fits neither sample at this index. A longer input has it.
-- This is why equivalence via samples has a bound and normalize_exact does not.
theorem index_limit :
    normalizeProjection (.text 8) (.unit 9) ≠ .fixed .undef ∧
    (∀ x ∈ samples (.text 8), Projection.apply x (.unit 9) = .undef) ∧
    ∃ x : Datum, x.WellFormed ∧ x.shape = .text 8 ∧
      Projection.apply x (.unit 9) ≠ .undef := by
  refine ⟨by decide +kernel, ?_, .text [0,1,2,3,4,5,6,7,8,9], ?_, ?_⟩
  · have h : (samples (.text 8)).all (fun x =>
        decide (Projection.apply x (.unit 9) = .undef)) = true := by decide +kernel
    exact fun x hx => of_decide_eq_true ((checked_all _ _).mp h x hx)
  · exact (Datum.wellFormed_iff _).mp (by decide +kernel)
  · decide +kernel

-- Equality of public observations requires both proof obligations.
theorem prototype_collision :
    observe (.prototype .length) = observe .typeError ∧
    (Output.prototype .length : Output Datum) ≠ .typeError ∧
    (Output.prototype .length : Output Datum).isolated = false := by decide +kernel

theorem metadata_collision :
    observe (.ret .null false true) = observe (.ret .null true false) ∧
    (Output.ret .null false true : Output Datum) ≠ .ret .null true false ∧
    ¬ (Output.ret .null true false : Output Datum).Canonical := by
  exact ⟨rfl,by decide,fun h => by cases h⟩

private def exampleFn (pre : Guard) (body : Tree Atom) (post : Expect) : Function :=
  {name := "probe",offset := 0,exported := true,param := "x",body,
   domain := {base := .string},pre,post}

private def one : Function :=
  exampleFn (.both (.has 0) (.neg (.has 1))) (.leaf (.unit false 0)) .arg

private def lengthEight : Function :=
  exampleFn (.has 7) (.leaf (.length false)) (.lit (.number (Number.ofNat 8)))

private def blocked : Function :=
  exampleFn (.const true) (.leaf (.unit false 0)) .typeError

-- The first unit equals the entire input on this precondition.
theorem one_proved : analyze one = .proved (.text [65]) := by rfl

theorem one_valid : Valid one := by
  have h := analyze_sound one
  rw [one_proved] at h
  exact h.2.1

-- The first width-eight sample agrees. The second, of length nine, fails.
theorem length_refuted :
    analyze lengthEight = .refuted (.text [97,98,99,100,101,102,103,104,105]) := by rfl

theorem length_invalid : ¬ Valid lengthEight := by
  have h := analyze_sound lengthEight
  rw [length_refuted] at h
  exact h.2.2

theorem prototype_blocked : analyze blocked = .blocked (.text []) := by rfl

theorem empty : analyze (exampleFn (.const false) (.leaf .input) .arg) = .empty := by rfl

theorem unsupported : analyze (exampleFn (.const true) (.leaf (.unit false 8)) .arg) =
    .unsupported := by rfl

end JsProof.Values.EquivalenceTests

#print axioms JsProof.Values.EquivalenceTests.singleton_arguments
#print axioms JsProof.Values.EquivalenceTests.text_aliases
#print axioms JsProof.Values.EquivalenceTests.samples_count
#print axioms JsProof.Values.EquivalenceTests.index_limit
#print axioms JsProof.Values.EquivalenceTests.prototype_collision
#print axioms JsProof.Values.EquivalenceTests.metadata_collision
#print axioms JsProof.Values.EquivalenceTests.one_proved
#print axioms JsProof.Values.EquivalenceTests.one_valid
#print axioms JsProof.Values.EquivalenceTests.length_refuted
#print axioms JsProof.Values.EquivalenceTests.length_invalid
#print axioms JsProof.Values.EquivalenceTests.prototype_blocked
#print axioms JsProof.Values.EquivalenceTests.empty
#print axioms JsProof.Values.EquivalenceTests.unsupported

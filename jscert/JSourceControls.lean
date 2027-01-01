import JSourceInteger

/-! Nonvacuity and separation checks for the projection.

This small interpretation witnesses the stated assumptions, without
claiming that Coq's binary64 has at most one NaN. The arbitrary
off-domain values of floor, mult and sign are never used to justify
any Coq arithmetic result. Formatting still requires a local Writes
proof. The negative controls operate on Lean interpretations only. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

set_option exponentiation.threshold 4096
open Values Typed

def canonical : Encoding Number := ⟨id,fun eq => eq⟩

def external : External Number where
  absolute := magnitude
  floor := magnitudeFloor
  sign x := unitSign (Binary64.negative x.bits)
  mult s a :=
    if s = unitSign false then a else if s = unitSign true then a.negate else .nan
  from_string s := fromText (widen s)
  to_string n := (numberString n).toList.map fun c => ⟨c.toNat % 256, Nat.mod_lt _ (by decide)⟩
  lt_bool x y := decide (x.rank < y.rank)
  int_of_char c := Int.ofNat c.val
  nan := .nan
  zero := .posZero
  neg_zero := .negZero
  one := Number.ofNat 1
  infinity := .posInfinity
  neg_infinity := .negInfinity

theorem witnessed : IntegerParts external canonical := by
  refine ⟨⟨⟨⟨rfl,rfl,rfl⟩,rfl⟩,rfl,rfl⟩,?_,?_,?_,?_⟩
  · exact fun _ _ _ => rfl
  · exact fun _ _ => rfl
  · exact fun _ _ _ => rfl
  · intro s a b eq
    change s = unitSign b at eq
    subst s
    have neg : unitSign true ≠ unitSign false := by decide +kernel
    cases b <;> simp only [external,canonical,id,neg,Bool.false_eq_true,↓reduceIte]

theorem available : FiniteLess external canonical ∧ ByteOrder external ∧
    (∀ p, Reads external canonical p) := by
  refine ⟨fun _ _ _ _ => rfl,?_,?_⟩
  · intro x y
    exact Int.ofNat_lt
  · intro p
    cases p <;> first | trivial | rfl

theorem orderedPrimitive (a b : Prim Number) :
    F.inequality_test_primitive_2 (asPrim canonical a) (asPrim canonical b) =
      asPrim canonical (inequality_test_primitive external a b) := by
  apply primitiveLess witnessed.toLimits available.1 available.2.1
  cases a <;> cases b <;> first | trivial | exact ⟨available.2.2 _,available.2.2 _⟩

theorem castPrimitive (p : Prim Number) :
    F.convert_number_to_integer_1 (F.convert_prim_to_number_1 (asPrim canonical p)) =
      asNum canonical (convert_primitive_to_integer external p) :=
  primitiveInteger witnessed _ (available.2.2 p)

def negativeHalf : Number := .signed true ⟨1022 * Binary64.unit,by decide⟩

theorem signedZero :
    F.convert_number_to_integer_1 (asNum canonical negativeHalf) =
      asNum canonical Number.negZero := by
  apply Subtype.ext
  rw [integerKernel]
  rfl

theorem numericText :
    F.convert_prim_to_string_1 (asPrim canonical (.prim_number Number.negZero)) =
      asBytes [48] := by
  exact toText (ext := external) _ (by rfl)

/-- Two NaN encodings can agree on their JavaScript Number interpretation
while being distinct in Coq's propositional equality. One additional
tag on each Number suffices to model the failure. -/
def tagged : External (Number × Bool) where
  absolute x := (external.absolute x.1,false)
  floor x := (external.floor x.1,false)
  sign x := (external.sign x.1,false)
  mult x y := (external.mult x.1 y.1,false)
  from_string s := (external.from_string s,false)
  to_string n := external.to_string n.1
  lt_bool x y := external.lt_bool x.1 y.1
  int_of_char := external.int_of_char
  nan := (.nan,false)
  zero := (.posZero,false)
  neg_zero := (.negZero,false)
  one := (Number.ofNat 1,false)
  infinity := (.posInfinity,false)
  neg_infinity := (.negInfinity,false)

theorem payloadCollapse :
    let alt : Number × Bool := (.nan,true)
    let val := Val.value_prim (Prim.prim_number alt)
    convert_number_to_bool tagged alt = true ∧ alt.1.truth = false ∧
    strict_equality_test tagged val val = true ∧ alt.1.strictEqual alt.1 = false ∧
    ¬same_value tagged val (.value_prim (.prim_number tagged.nan)) ∧
    alt.1.sameValue tagged.nan.1 = true := by
  simp only [same_value,type_of,type_of_prim]
  decide +kernel

theorem badParser :
    let bad := { external with from_string := fun _ => Number.nan }
    let zero := Prim.prim_string []
    ¬ Reads bad canonical zero ∧
    F.convert_prim_to_number_1 (asPrim canonical zero) ≠
      asNum canonical (convert_prim_to_number bad zero) := by
  intro bad zero
  have eq : F.convert_prim_to_number_1 (asPrim canonical zero) = asNum canonical Number.posZero :=
    toNumber witnessed.toNumerals zero (available.2.2 zero)
  rw [eq]
  constructor
  · intro q
    change Number.nan = Number.posZero at q
    contradiction
  · intro q
    have := congrArg Subtype.val q
    change num Number.posZero = num Number.nan at this
    cases this

theorem badAlphabet :
    let bad := { external with int_of_char := fun _ => 0 }
    inequality_test_string bad [65] [66] = false ∧
      decide (widen [65] < widen [66]) = true := by
  decide +kernel

/-- The helper on the Lean side ignores a tag that disagrees with the
actual operands. Its theorem therefore requires both typing premises. -/
theorem mismatchedTag :
    let a := Val.value_prim (Prim.prim_bool (N := Number) false)
    let b := Val.value_prim (Prim.prim_bool (N := Number) true)
    equality_test_for_same_type external .type_null a b = true ∧
    (F.equality_test_for_same_type_3 F.type_null_0 (asVal canonical a) (asVal canonical b)).val =
      flag false := by
  constructor
  · rfl
  · change op {} "equality_test_for_same_type" [atom "type_null",flag false,flag true] = _
    simp only [op,atom,flag,T.ok,List.all_cons,List.all_nil]
    rfl

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.witnessed
#print axioms JsProof.JSCert.Source.available
#print axioms JsProof.JSCert.Source.orderedPrimitive
#print axioms JsProof.JSCert.Source.castPrimitive
#print axioms JsProof.JSCert.Source.signedZero
#print axioms JsProof.JSCert.Source.numericText
#print axioms JsProof.JSCert.Source.payloadCollapse
#print axioms JsProof.JSCert.Source.badParser
#print axioms JsProof.JSCert.Source.badAlphabet
#print axioms JsProof.JSCert.Source.mismatchedTag

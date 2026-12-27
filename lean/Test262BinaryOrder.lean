import Test262CompoundArithmetic
import Test262StringInteger
import ObjectArraySortOrder

/-!
ECMA-262 2025 §7.2.12. A successful comparison may still be unordered.
For mixed numeric types the finite Number is compared in exact units of
2^(-1074), so an arbitrary BigInt is never rounded to the nearest Number.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BinaryScript
open Values Objects
open GeneratorMeta (V key str flag num unpack repack guarded)
open Objects.Compound (Binary)
open ObjectBox (World State)

open NumberOps (numerator scale)

def textLess (x y : Text) : Bool := !ArraySort.lex y x

theorem textLess_iff {x y : Text} :
    textLess x y = true ↔ ArraySort.lex x y = true ∧ x ≠ y := by
  rw [textLess, Bool.not_eq_true']
  constructor
  · intro h
    cases ArraySort.lex_total x y with
    | inl xy =>
      refine ⟨xy, ?_⟩
      intro eq
      subst y
      rw [xy] at h
      cases h
    | inr yx => rw [yx] at h; cases h
  · rintro ⟨xy, ne⟩
    cases h : ArraySort.lex y x with
    | true => exact False.elim (ne (ArraySort.lex_antisymm xy h))
    | false => rfl

def mixed (bigFirst : Bool) (i : Int) (x : Number) : Option Bool :=
  match numerator (.number x) with
  | some n => some (if bigFirst then decide (i * (scale : Int) < n)
                    else decide (n < i * (scale : Int)))
  | none => if x.isNaN then none else some (ObjectBox.sign x != bigFirst)

theorem mixed_left (h : numerator (.number x) = some n) :
    mixed true i x = some true ↔ i * (scale : Int) < n := by
  rw [mixed, h]
  exact Option.some.injEq _ _ |>.to_iff |>.trans decide_eq_true_eq.to_iff

theorem mixed_right (h : numerator (.number x) = some n) :
    mixed false i x = some true ↔ n < i * (scale : Int) := by
  rw [mixed, h]
  exact Option.some.injEq _ _ |>.to_iff |>.trans decide_eq_true_eq.to_iff

theorem mixed_nan (b : Bool) (i : Int) : mixed b i .nan = none := rfl

theorem mixed_infinite (i : Int) :
    mixed true i .posInfinity = some true ∧ mixed false i .posInfinity = some false ∧
    mixed true i .negInfinity = some false ∧ mixed false i .negInfinity = some true :=
  ⟨rfl,rfl,rfl,rfl⟩

def numericLess (x y : V) : Option (Option Bool) :=
  match x,y with
  | .primitive (.number a),.primitive (.number b) => some (a.lessThan b)
  | .primitive (.big i),.primitive (.number b) => some (mixed true i b)
  | .primitive (.number a),.primitive (.big j) => some (mixed false j a)
  | .primitive (.big i),.primitive (.big j) => some (some (decide (i < j)))
  | _,_ => none

def primitiveLess (x y : V) : Option (Objects.Completion (Option Bool)) := do
  match x,y with
  | .primitive (.text a),.primitive (.text b) => return .normal (some (textLess a b))
  | .primitive (.big i),.primitive (.text b) =>
    return .normal ((BigIntText.parse b).map fun j => decide (i < j))
  | .primitive (.text a),.primitive (.big j) =>
    return .normal ((BigIntText.parse a).map fun i => decide (i < j))
  | _,_ =>
    let .normal a ← Compound.numeric x | return .typeError
    let .normal b ← Compound.numeric y | return .typeError
    return .normal (← numericLess a b)

theorem string_big_less (a : Text) (j : Int) :
    primitiveLess (.primitive (.text a)) (.primitive (.big j)) = some (.normal (some true)) ↔
      ∃ i, BigIntText.Literal a i ∧ i < j := by
  change some (Objects.Completion.normal ((BigIntText.parse a).map fun i => decide (i < j))) =
      some (.normal (some true)) ↔ _
  constructor
  · intro ok
    cases parsed : BigIntText.parse a with
    | none => rw [parsed] at ok; cases ok
    | some i =>
      rw [parsed] at ok
      have yes : decide (i < j) = true := Option.some.inj (Objects.Completion.normal.inj (Option.some.inj ok))
      exact ⟨i, BigIntText.parse_iff.mp parsed, of_decide_eq_true yes⟩
  · rintro ⟨i,lit,lt⟩
    rw [BigIntText.parse_iff.mpr lit]
    change some (Objects.Completion.normal (some (decide (i < j)))) = _
    rw [decide_eq_true lt]

theorem invalid_big_string (a : Text) (j : Int) (bad : ∀ i, ¬ BigIntText.Literal a i) :
    primitiveLess (.primitive (.text a)) (.primitive (.big j)) = some (.normal none) ∧
    primitiveLess (.primitive (.big j)) (.primitive (.text a)) = some (.normal none) := by
  have no := BigIntText.syntax_iff.mpr bad
  constructor
  · change some (Objects.Completion.normal ((BigIntText.parse a).map fun i => decide (i < j))) = _
    rw [no]; rfl
  · change some (Objects.Completion.normal ((BigIntText.parse a).map fun i => decide (j < i))) = _
    rw [no]; rfl

end JsProof.Test262.BinaryScript

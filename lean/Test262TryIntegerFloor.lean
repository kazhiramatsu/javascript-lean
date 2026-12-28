import Test262ConstantNumbers
import Test262ThrowValueLaws

/-!
ES2025 Math.floor and the short-circuit condition in checkValue. A nonintegral binary64 input is enclosed strictly between z and z+1 at the common 2^1074 scale. Conversion of z back to binary64 must be exact. Special values and integral inputs, including negative zero, return unchanged.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryInteger
open Values (Number)
open NumberOps (scale numerator isInteger Exact isInteger_iff)
open GeneratorMeta (unpack)

def Integral (x : Number) := ∃ z, Exact (.number x) z

def Admitted (x : Number) := x = .posInfinity ∨ x = .negInfinity ∨ Integral x

inductive Floor : Number → Number → Prop where
  | special : x.isFinite = false → Floor x x
  | integral : Exact (.number x) z → Floor x x
  | between : numerator (.number x) = some u →
      z * (scale : Int) < u → u < (z+1) * (scale : Int) →
      Exact (.number y) z → ¬Integral x → Floor x y

def floor (x : Number) : Option Number := do
  if x.isFinite then
    if isInteger (.number x) then pure x
    else
      let u ← numerator (.number x)
      let z := u / (scale : Int)
      let y := Number.ofInt z
      guard (decide (z * (scale : Int) < u))
      guard (decide (u < (z+1) * (scale : Int)))
      guard (decide (numerator (.number y) = some (z * (scale : Int))))
      pure y
  else pure x

theorem floor_sound {x y} (ok : floor x = some y) : Floor x y := by
  unfold floor at ok
  cases fin : x.isFinite with
  | false =>
    rw [fin] at ok
    cases ok
    exact .special fin
  | true =>
    rw [fin,ite_eq_left rfl] at ok
    cases int : isInteger (.number x) with
    | true =>
      rw [int,ite_eq_left rfl] at ok
      cases ok
      obtain ⟨_,h⟩ := (isInteger_iff _).mp int
      exact .integral h
    | false =>
      rw [int,ite_eq_right Bool.false_ne_true] at ok
      obtain ⟨u,val,ok⟩ := unpack ok
      obtain ⟨_,lo,ok⟩ := unpack ok
      obtain ⟨_,hi,ok⟩ := unpack ok
      obtain ⟨_,repr,eq⟩ := unpack ok
      cases eq
      refine .between (z := u / (scale : Int)) val
        (of_decide_eq_true (GeneratorMeta.guarded lo))
        (of_decide_eq_true (GeneratorMeta.guarded hi))
        (by unfold Exact; exact of_decide_eq_true (GeneratorMeta.guarded repr)) ?_
      intro h
      have bad := (isInteger_iff _).mpr h
      rw [int] at bad
      cases bad

theorem finite_of_integral {x} (ok : Integral x) : x.isFinite = true := by
  obtain ⟨z,h⟩ := ok
  exact h.finite

theorem special_cases {x : Number} (h : x.isFinite = false) :
    x = .nan ∨ x = .posInfinity ∨ x = .negInfinity := by
  by_cases nan : x = .nan
  · exact .inl nan
  by_cases pos : x = .posInfinity
  · exact .inr (.inl pos)
  by_cases neg : x = .negInfinity
  · exact .inr (.inr neg)
  have bad := (Number.isFinite_iff x).mpr ⟨nan,pos,neg⟩
  rw [h] at bad
  cases bad

theorem strictly_integral {x y : Number} (eq : y.strictEqual x = true)
    (h : Integral y) : Integral x := by
  rcases ((Number.strictEqual_iff _ _).mp eq).2.2 with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
  · exact h
  · exact ⟨0,rfl⟩
  · exact ⟨0,rfl⟩

theorem Floor.equal_iff {x y} (h : Floor x y) :
    y.strictEqual x = true ↔ Admitted x := by
  cases h with
  | special no =>
    rcases special_cases no with rfl | rfl | rfl
    · constructor
      · intro impossible;cases impossible
      · rintro (bad|bad|i)
        · cases bad
        · cases bad
        · cases finite_of_integral i
    · exact ⟨fun _ => .inl rfl,fun _ => rfl⟩
    · exact ⟨fun _ => .inr (.inl rfl),fun _ => rfl⟩
  | integral good =>
    exact ⟨fun _ => .inr (.inr ⟨_,good⟩),fun _ =>
      (Number.strictEqual_self _).mpr ((Number.isFinite_iff _).mp good.finite).1⟩
  | between actual _ _ good noninteger =>
    constructor
    · intro h
      exact False.elim (noninteger (strictly_integral h ⟨_,good⟩))
    · rintro (rfl|rfl|h)
      · cases actual
      · cases actual
      · exact False.elim (noninteger h)

structure Guard where
  rounded : Number
  checkedNaN : Bool
  throws : Bool

def query (x : Number) : Option Guard := do
  let y ← floor x
  if y.strictEqual x then pure ⟨y,true,x.isNaN⟩
  else pure ⟨y,false,true⟩

theorem query_spec {x g} (hit : query x = some g) :
    Floor x g.rounded ∧ g.checkedNaN = !g.throws ∧
      (g.throws = false ↔ Admitted x) := by
  obtain ⟨y,done,hit⟩ := unpack hit
  have spec := floor_sound done
  have yes := spec.equal_iff
  cases same : y.strictEqual x with
  | true =>
    rw [same] at hit
    cases hit
    have ok := ((Number.strictEqual_iff _ _).mp same).2.1
    have no : x.isNaN = false := by
      cases x with
      | nan => exact False.elim (ok rfl)
      | signed => rfl
    exact ⟨spec,by change true = !x.isNaN; rw [no];rfl,
      fun _ => yes.mp same,fun _ => no⟩
  | false =>
    rw [same] at hit
    cases hit
    rw [same] at yes
    exact ⟨spec,rfl,⟨fun bad => (by cases bad),fun h => (by cases yes.mpr h)⟩⟩

end JsProof.Test262.TryInteger

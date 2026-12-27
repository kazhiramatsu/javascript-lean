import Test262NumericText

/-! The digit judgment consumes exactly a maximal prefix in its radix.
The conversion judgment distinguishes a missing parse from a numeral
requiring more decimal work than the verifier can certify. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumericText
open Values

inductive Scans (base : Nat) : Nat → Nat → Text → Digits → Prop where
  | nil (v k) : Scans base v k [] ⟨v,k,[]⟩
  | stop {v k u us} (no : digit base u = none) :
      Scans base v k (u :: us) ⟨v,k,u :: us⟩
  | next {v k u us n d} (yes : digit base u = some n)
      (rest : Scans base (v*base+n) (k+1) us d) :
      Scans base v k (u :: us) d

variable {b v k : Nat} {s : Text} {d : Digits}

theorem scan_complete (base v k : Nat) (s : Text) :
    Scans base v k s (scan base v k s) := by
  induction s generalizing v k with
  | nil => exact .nil _ _
  | cons u us ih =>
    rw [scan]
    cases ok : digit base u with
    | none => exact .stop ok
    | some n => exact .next ok (ih _ _)

theorem Scans.result (h : Scans b v k s d) : scan b v k s = d := by
  induction h with
  | nil => rfl
  | stop no => rw [scan,no]
  | next yes _ ih => rw [scan,yes]; exact ih

theorem scan_iff : scan b v k s = d ↔ Scans b v k s d := by
  exact ⟨fun h => h ▸ scan_complete _ _ _ _, Scans.result⟩

theorem Scans.length (h : Scans b v k s d) : d.count + d.rest.length = k + s.length := by
  induction h with
  | nil => rfl
  | stop => rfl
  | @next v k u us n d _ _ ih =>
    rw [ih,List.length_cons,Nat.add_assoc,Nat.add_comm 1]

theorem Scans.stopped (h : Scans b v k s d) :
    ∀ u us, d.rest = u :: us → digit b u = none := by
  induction h with
  | nil => intro _ _ eq; cases eq
  | stop no => intro _ _ eq; cases eq; exact no
  | next _ _ ih => exact ih

theorem Scans.unique {e : Digits} (left : Scans b v k s d) (right : Scans b v k s e) : d = e :=
  left.result.symm.trans right.result

theorem reduce_exact (n fuel : Nat) :
    (reduce n fuel).1 * 10^(reduce n fuel).2 = n := by
  induction fuel generalizing n with
  | zero => exact Nat.mul_one n
  | succ fuel ih =>
    rw [reduce]
    split
    next ok =>
      dsimp only
      rw [Nat.pow_succ,← Nat.mul_assoc,ih]
      exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero ok.2)
    · exact Nat.mul_one n

def Value : Option Literal → Number → Prop
  | none, x => x = .nan
  | some (.infinity neg), x => x = (if neg then .negInfinity else .posInfinity)
  | some (.integer n), x => Decimal.Rounded false n 1 x
  | some (.decimal neg c e), x =>
    c < 10^20 ∧ e.natAbs ≤ 4096 ∧
      Decimal.Rounded neg (Decimal.parts c e).1 (Decimal.parts c e).2 x

def Converts (s : Text) (x : Number) : Prop :=
  s.length ≤ 1024 ∧ Value (parse (trim s)) x

theorem evaluate_iff (lit : Option Literal) (x : Number) :
    evaluate lit = some x ↔ Value lit x := by
  cases lit with
  | none => exact ⟨fun h => (Option.some.inj h).symm, fun h => congrArg some (Eq.symm h)⟩
  | some l =>
    cases l with
    | infinity neg => exact ⟨fun h => (Option.some.inj h).symm, fun h => congrArg some (Eq.symm h)⟩
    | integer n => exact Decimal.ofRatio_iff _ _ _ _
    | decimal neg c e => exact Decimal.ofParts_iff _ _ _ _

theorem toNumber_iff (s : Text) (x : Number) : toNumber s = some x ↔ Converts s x := by
  rw [toNumber, Converts]
  constructor
  · intro ok
    split at ok
    next size => exact ⟨size,(evaluate_iff _ _).mp ok⟩
    · cases ok
  · rintro ⟨size,result⟩
    rw [ite_eq_left size]
    exact (evaluate_iff _ _).mpr result

theorem Converts.unique {x y : Number} (a : Converts s x) (b : Converts s y) : x = y :=
  Option.some.inj (((toNumber_iff _ _).mpr a).symm.trans ((toNumber_iff _ _).mpr b))

theorem invalid_iff (s : Text) : toNumber s = some .nan ↔
    s.length ≤ 1024 ∧ parse (trim s) = none := by
  rw [toNumber_iff,Converts]
  constructor
  · rintro ⟨size,hit⟩
    refine ⟨size,?_⟩
    cases parsed : parse (trim s) with
    | none => rfl
    | some l =>
      rw [parsed] at hit
      cases l with
      | infinity neg => cases neg <;> cases hit
      | decimal _ _ _ => exact False.elim (hit.2.2.not_nan rfl)
      | integer _ => exact False.elim (Decimal.Rounded.not_nan hit rfl)
  · rintro ⟨size,invalid⟩
    exact ⟨size,by rw [invalid]; exact rfl⟩

theorem empty (s : Text) (size : s.length ≤ 1024) (spaces : trim s = []) :
    toNumber s = some .posZero := by
  rw [toNumber,ite_eq_left size,spaces]
  rw [parse,evaluate,Decimal.ofParts,ite_eq_left (by decide : Decimal.admitted 0 0 = true)]
  exact Decimal.ofRatio_zero false (by decide : 0 < 1)

theorem too_large (s : Text) (big : 1024 < s.length) : toNumber s = none := by
  rw [toNumber,ite_eq_right (Nat.not_le_of_gt big)]

theorem decimal_domain {neg : Bool} {c : Nat} {e : Int}
    (within : s.length ≤ 1024) (parsed : parse (trim s) = some (.decimal neg c e)) :
    (∃ x, toNumber s = some x) ↔ c < 10^20 ∧ e.natAbs ≤ 4096 := by
  unfold toNumber
  rw [ite_eq_left within,parsed]
  exact Decimal.ofParts_domain neg c e

theorem decimal_zero {neg : Bool} {e : Int}
    (within : s.length ≤ 1024) (parsed : parse (trim s) = some (.decimal neg 0 e))
    (small : e.natAbs ≤ 4096) : toNumber s = some (.signed neg 0) := by
  rw [toNumber,ite_eq_left within,parsed,evaluate,Decimal.ofParts,
    ite_eq_left ((Decimal.admitted_iff _ _).mpr ⟨by decide,small⟩)]
  cases e with
  | ofNat k =>
    simp only [Decimal.parts,Nat.zero_mul]
    exact Decimal.ofRatio_zero neg (Nat.zero_lt_one)
  | negSucc k => exact Decimal.ofRatio_zero neg (Decimal.parts_positive 0 (.negSucc k))

end JsProof.Test262.NumericText

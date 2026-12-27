import Test262Decimal

/- Equivalent fractions, signed alternatives and exact finite inputs.
   These consequences use the semantic specification of rounding. They
   do not depend on the exponent or interval selection algorithm. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Decimal
open Values Values.Binary64

variable {n d p q m : Nat} {negative : Bool} {x : Number}

theorem error_scale (same : n * q = p * d) (k : Nat) :
    error n d k * q = error p q k * d := by
  have grid : point d k * q = point q k * d := Nat.mul_right_comm _ _ _
  rw [error,error,distance,distance,Nat.add_mul,Nat.add_mul,Nat.sub_mul,Nat.sub_mul,
    Nat.sub_mul,Nat.sub_mul,same,grid]

theorem Nearest.scale_congr (result : Nearest n d m)
    (hd : 0 < d) (hq : 0 < q) (same : n * q = p * d) : Nearest p q m := by
  refine ⟨result.1,?_⟩
  intro k hk
  rcases result.2 k hk with eq|lt|⟨eq,even,odd⟩
  · exact .inl eq
  · have cmp := Nat.mul_lt_mul_of_pos_right lt hq
    rw [error_scale same,error_scale same] at cmp
    exact .inr (.inl (Nat.lt_of_not_ge (fun opp =>
      Nat.not_lt_of_ge (Nat.mul_le_mul_right _ opp) cmp)))
  · have cmp := congrArg (· * q) eq
    rw [error_scale same,error_scale same] at cmp
    have equality := Nat.le_antisymm
      (Nat.le_of_mul_le_mul_right (Nat.le_of_eq cmp) hd)
      (Nat.le_of_mul_le_mul_right (Nat.le_of_eq cmp.symm) hd)
    exact .inr (.inr ⟨equality,even,odd⟩)

theorem error_cross (same : n * q = p * d) (k : Nat) :
    error (n * scale) d k * q = error (p * scale) q k * d :=
  error_scale (by rw [Nat.mul_right_comm n,same,Nat.mul_right_comm p]) k

theorem Nearest.equivalent (result : Nearest (n * scale) d m)
    (hd : 0 < d) (hq : 0 < q) (same : n * q = p * d) : Nearest (p * scale) q m :=
  result.scale_congr hd hq (by rw [Nat.mul_right_comm n,same,Nat.mul_right_comm p])

theorem Rounded.equivalent (result : Rounded negative n d x)
    (hq : 0 < q) (same : n * q = p * d) : Rounded negative p q x := by
  obtain ⟨hd,k,best,eq⟩ := result
  exact ⟨hq,k,best.equivalent hd hq same,eq⟩

theorem ofRatio_congr (negative : Bool) (hd : 0 < d) (hq : 0 < q) (same : n * q = p * d) :
    ofRatio negative n d = ofRatio negative p q := by
  obtain ⟨out,hit⟩ := ofRatio_total negative n hd
  have result := (ofRatio_iff _ _ _ _).mp hit
  exact hit.trans ((ofRatio_iff _ _ _ _).mpr (result.equivalent hq same)).symm

theorem ofParts_congr (negative : Bool) {a b : Nat} {e f : Int}
    (first : admitted a e = true) (second : admitted b f = true)
    (same : (parts a e).1 * (parts b f).2 = (parts b f).1 * (parts a e).2) :
    ofParts negative a e = ofParts negative b f := by
  rw [ofParts,ofParts,ite_eq_left first,ite_eq_left second]
  exact ofRatio_congr negative (parts_positive _ _) (parts_positive _ _) same

-- For an input of either sign the same-sign zero is at most t away.
-- Every nonzero opposite-sign candidate has strictly larger error.
theorem Nearest.opposite {t : Nat} (best : Nearest t d m)
    (hd : 0 < d) {k : Nat} (pos : 0 < k) :
    error t d m < t + point d k := by
  have zero : point d 0 = 0 := by
    rw [point,subnormal_interval (Nat.zero_le _),Nat.zero_mul]
  have bound := (best.2 0 (Nat.zero_le _)).le
  have strict := point_lt hd pos
  rw [zero] at strict
  have origin : error t d 0 = t := by
    rw [error,zero,distance,Nat.sub_zero,Nat.zero_sub,Nat.add_zero]
  rw [origin] at bound
  exact Nat.lt_of_le_of_lt bound (Nat.lt_add_of_pos_right strict)

theorem Rounded.all_candidates (result : Rounded negative n d x) :
    ∃ m, x.bits = pack negative m ∧ m ≤ infinity ∧
      (∀ k, k ≤ infinity → Prefers (n * scale) d m k) ∧
      (∀ k, 0 < k → k ≤ infinity → error (n * scale) d m < n * scale + point d k) := by
  obtain ⟨k,best,eq⟩ := result.encoding
  exact ⟨k,eq,best.1,best.2,fun _ pos _ => best.opposite result.1 pos⟩

theorem rank_exact (hd : 0 < d) (bound : m ≤ infinity) :
    rank (point d m) d = m := by
  apply (nearest_iff _ hd _).mp
  refine ⟨bound,?_⟩
  intro k _
  rcases Nat.lt_trichotomy k m with lt|eq|gt
  · right
    left
    have h := point_lt hd lt
    rw [error,error,distance,distance,Nat.sub_self,Nat.sub_eq_zero_of_le (Nat.le_of_lt h)]
    rw [Nat.add_zero,Nat.add_zero]
    exact Nat.sub_pos_of_lt h
  · exact .inl eq.symm
  · right
    left
    have h := point_lt hd gt
    rw [error,error,distance,distance,Nat.sub_self,Nat.sub_eq_zero_of_le (Nat.le_of_lt h)]
    rw [Nat.add_zero,Nat.zero_add]
    exact Nat.sub_pos_of_lt h

theorem finite_roundtrip {s : Bool} {u : Nat} (input : x.finiteUnits = some (s,u)) :
    ofRatio s u scale = some x := by
  cases x with
  | nan => cases input
  | signed neg mag =>
    rw [Number.finiteUnits] at input
    split at input
    next finite =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj input)
      have bound := Nat.le_of_lt finite
      have eq := rank_exact scale_pos bound
      rw [ofRatio,ite_eq_right (Nat.ne_of_gt scale_pos)]
      change some (Number.fromMagnitude neg (rank (point scale mag.val) scale)) = _
      rw [eq,Number.fromMagnitude,dite_eq_left bound]
    · cases input

end JsProof.Test262.Decimal

import JSourceIndexFormat

/-! Verify the exact candidate loop used by numberString. It can stop
early on a shorter matching spelling. Otherwise the zero-power step is
in range and always matches, making the fallback unreachable. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Values Test262
set_option exponentiation.threshold 4096

open Test262.Decimal

private abbrev Carry := Option String × Unit

private def offer (x : Nat) (p : Int) (a b m : Nat) (_ : Carry) : Id (ForInStep Carry) :=
  if (ofRatio false (m * a) b == some (.ofNat x)) then
    pure (.done (some ("" ++ formatDigits m p), ()))
  else pure (.yield (none, ()))

private def handle (z : Id Carry) : Id (ForInStep Carry) := do
  let w ← z
  match w.1 with
  | some r => pure (.done (some r,()))
  | none => pure (.yield (none,()))

private def candidates (x : Nat) (p : Int) (a b : Nat) : Id Carry :=
  let u := x * scale
  let q := u * b / (scale * a)
  let r := Binary64.roundEven (u * b) (scale * a)
  forIn [r,q,q+1] (none,()) (offer x p a b)

private def advance (x : Nat) (e : Int) (i : Nat) (_ : Carry) : Id (ForInStep Carry) :=
  let p := e - i
  let (a,b) := parts 1 p
  handle (candidates x p a b)

private theorem offered {x p : Nat} (positive : 0 < x) (small : x < 10^10)
    (power : p ≤ 10) (ms : List Nat) (ok : ∀ m ∈ ms, m ≤ x / 10^p + 1) :
    forIn ms (none,()) (offer x p (10^p) 1) = pure (some x.repr,()) ∨
    forIn ms (none,()) (offer x p (10^p) 1) = pure (none,()) := by
  induction ms with
  | nil => exact .inr rfl
  | cons m ms ih =>
    by_cases hit : (ofRatio false (m * 10^p) 1 == some (.ofNat x)) = true
    · have same := NumberInput.candidate positive small power (ok m (.head _)) hit
      left
      rw [List.forIn_cons,offer,ite_eq_left hit,same,String.empty_append]
      rfl
    · rw [List.forIn_cons,offer,ite_eq_right hit]
      exact ih (fun n h => ok n (.tail _ h))

private theorem round_bound (x p : Nat) :
    Binary64.roundEven (x * scale * 1) (scale * 10^p) ≤ x / 10^p + 1 := by
  rw [Binary64.roundEven,Nat.mul_one,Nat.mul_comm x,
      Nat.mul_div_mul_left _ _ scale_pos]
  dsimp only
  split <;> omega

private theorem zero_hit {x : Nat} (small : x < 10^10) :
    forIn [Binary64.roundEven (x * scale * 1) (scale * 10^0), x/10^0, x/10^0 + 1]
      (none,()) (offer x 0 (10^0) 1) = pure (some x.repr,()) := by
  have round : Binary64.roundEven (x * scale * 1) (scale * 10^0) = x := by
    rw [Nat.pow_zero,Nat.mul_one,Nat.mul_one,Binary64.roundEven,Nat.mul_div_cancel _ scale_pos,
      Nat.mul_mod_left]
    dsimp only
    rw [Nat.sub_zero]
    exact ite_eq_left (.inl scale_pos)
  have standard : formatDigits x 0 = x.repr := by
    by_cases z : x = 0
    · subst x
      rfl
    have h := NumberInput.format (Nat.pos_of_ne_zero z) small (by decide : 0 ≤ 10)
    rw [Nat.pow_zero,Nat.mul_one] at h
    exact h
  rw [round,List.forIn_cons,offer,Nat.pow_zero,Nat.mul_one,
      NumberInput.ratio (by omega : x ≤ 2^53),ite_eq_left ((NumberInput.selected _ _).mpr rfl),
      standard,String.empty_append]
  rfl


private def roundAt (x p : Nat) : Id Carry :=
  forIn [Binary64.roundEven (x * scale * 1) (scale * 10^p),
    x/10^p,x/10^p+1] (none,()) (offer x p (10^p) 1)

private theorem asRound (x i p : Nat) (e : Int) (exponent : e - i = p) :
    advance x e i (none,()) = handle (roundAt x p) := by
  have pow : parts 1 (p : Int) = (10^p,1) := by
    change (1 * 10^p,1) = _
    rw [Nat.one_mul]
  have q : x * scale * 1 / (scale * 10^p) = x / 10^p := by
    rw [Nat.mul_one,Nat.mul_comm x,Nat.mul_div_mul_left _ _ scale_pos]
  dsimp only [advance]
  rw [exponent,pow]
  apply congrArg handle
  dsimp only [candidates]
  rw [q]
  rfl

private theorem round_ok {x p : Nat} (positive : 0 < x) (small : x < 10^10)
    (num : p ≤ 10) :
    roundAt x p = (some x.repr,()) ∨ p ≠ 0 ∧ roundAt x p = (none,()) := by
  by_cases z : p = 0
  · subst p
    exact .inl (zero_hit small)
  have bounded : ∀ m ∈ [Binary64.roundEven (x * scale * 1) (scale * 10^p),
      x/10^p,x/10^p+1], m ≤ x / 10^p + 1 := by
    intro m h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact round_bound x p
    · exact Nat.le_succ _
    · exact Nat.le_refl _
  exact (offered positive small num _ bounded).imp_right (fun h => ⟨z,h⟩)

private theorem advance_step {x i : Nat} {e : Int} (positive : 0 < x) (small : x < 10^10)
    (before : (i : Int) ≤ e) (limit : e ≤ 10) :
    advance x e i (none,()) = pure (.done (some x.repr,())) ∨
      (i : Int) < e ∧ advance x e i (none,()) = pure (.yield (none,())) := by
  let p := (e - i).toNat
  have exponent : e - i = p := by unfold p;omega
  have num : p ≤ 10 := by unfold p;omega
  rw [asRound x i p e exponent]
  rcases round_ok positive small num with hit | ⟨ne,next⟩
  · rw [hit]; exact .inl rfl
  · rw [next]; exact .inr ⟨by omega,rfl⟩

private theorem loop {x : Nat} {e : Int} (positive : 0 < x) (small : x < 10^10)
    (limit : e ≤ 10) (i len : Nat) (before : (i:Int) ≤ e) (enough : e < (i+len : Nat)) :
    forIn (List.range' i len) (none,()) (advance x e) = pure (some x.repr,()) := by
  induction len generalizing i with
  | zero => omega
  | succ k ih =>
    rw [List.range'_succ,List.forIn_cons]
    rcases advance_step positive small before limit with hit | ⟨more,next⟩
    · rw [hit];rfl
    · rw [next]
      exact ih (i+1) (by omega) (by omega)

private theorem run {x : Nat} (positive : 0 < x) (small : x < 10^10) :
    forIn [:19] (none,()) (advance x
      (Int.ofNat (toString (x*scale)).length - (toString scale).length)) =
        pure (some x.repr,()) := by
  obtain ⟨lo,hi⟩ := NumberInput.power_bounds positive small
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact loop positive small hi 0 19 lo (by omega)

private theorem selected_run (f : Nat → Carry → Id (ForInStep Carry)) (g : Carry → Id String)
    {x : Nat} (positive : 0 < x) (small : x < 10^10)
    (same : ∀ i w, f i w = advance x
      (Int.ofNat (toString (x*scale)).length - (toString scale).length) i w)
    (finish : g (some x.repr,()) = x.repr) :
    Id.run (forIn [:19] (none,()) f >>= g) = x.repr := by
  rw [funext (fun i => funext (same i)),run positive small]
  exact finish

private theorem bind_congr {a b : Id Carry} {f g : Carry → Id (ForInStep Carry)}
    (h : a = b) (k : ∀ t, f t = g t) : (a >>= f) = (b >>= g) := by
  rw [h,funext k]

private def roundBlock (n : Number) (u : Nat) (e : Int)
    (i : Nat) (_ : Carry) : Id (ForInStep Carry) :=
  let p := e - i
  let (a,b) := parts 1 p
  let q := u*b / (scale*a)
  let r := Binary64.roundEven (u*b) (scale*a)
  handle (forIn [r,q,q+1] (none,()) fun m _ =>
    if ofRatio false (m*a) b == some n then pure (.done (some ("" ++ formatDigits m p),()))
    else pure (.yield (none,())))

private def roundText (n : Number) (u : Nat) := Id.run do
  let e := Int.ofNat (toString u).length - (toString scale).length
  let answer ← forIn [:19] (none,()) (roundBlock n u e)
  match answer.1 with
  | some s => pure s
  | none => pure ("" ++ formatDigits (u*5^1074) (-1074))

private theorem loopsCongr (f g : Nat → Carry → Id (ForInStep Carry)) (z w : Carry → Id String)
    (h : ∀ i k, f i k = g i k) (j : ∀ v, z v = w v) :
    Id.run (forIn [:19] (none,()) f >>= z) =
    Id.run (forIn [:19] (none,()) g >>= w) := by
  rw [funext (fun i => funext (h i)),funext j]

private theorem normalized (n : Number) (u : Nat) (nan : n.isNaN = false)
    (nz : ¬ n.isZero = true) (pos : Binary64.negative n.bits = false)
    (finite : n.finiteUnits = some (false,u)) : numberString n = roundText n u := by
  rw [numberString,nan,ite_eq_right (by decide),ite_eq_right nz,pos,finite]
  unfold roundText
  refine loopsCongr _ _ _ _ ?_ ?_
  · intro i w
    dsimp only [roundBlock,handle]
    refine bind_congr ?_ ?_
    · rfl
    · rintro ⟨t,r⟩
      cases t <;> rfl
  · rintro ⟨t,r⟩
    cases t <;> rfl

private theorem as_advance (x i : Nat) (e : Int) (w : Carry) :
    roundBlock (.ofNat x) (x * scale) e i w = advance x e i w := by
  dsimp only [roundBlock,advance,candidates]
  apply congrArg handle
  unfold offer
  rfl

theorem NumberInput.print {x : Nat} (small : x < 10^10) :
    numberString (.ofNat x) = x.repr := by
  by_cases z : x = 0
  · subst x
    rfl
  have sign := NumberInput.sign x
  have notZero : ¬ (Number.ofNat x).isZero = true :=
    fun h => z ((Number.natural_zero_iff _).mp h)
  rw [normalized _ _ sign.2 notZero sign.1 (Number.natural_exact (by omega : x ≤ 2^53))]
  rw [show (2:Nat)^1074 = scale from rfl]
  unfold roundText
  refine selected_run _ _ (Nat.pos_of_ne_zero z) small ?_ ?_
  · intro i w
    exact as_advance x i _ w
  · rfl

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.NumberInput.print

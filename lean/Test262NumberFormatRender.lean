import Test262NumberFormatLayout
import Test262NumberText

/-!
Three decimal layouts for ECMA-262 (2025) sections 21.1.3.2, .3 and .5.
The input to this layer has a validated precision. A shortest conversion
is admitted only with the uniqueness check. Nonfinite numbers and zero
have distinct branches and rounding a nonzero negative to zero retains
the minus sign.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.NumberFormat
open Values
open Values.Binary64 NumberText
set_option exponentiation.threshold 4096
inductive Mode where
  | fixed (fraction : Nat)
  | precise (exp : Bool) (fraction : Nat)
  | shortest (exp : Bool)
  deriving Repr, DecidableEq, Lean.ToExpr

def Mode.Valid : Mode → Prop
  | .fixed f | .precise _ f => f ≤ 100
  | .shortest _ => True

def Mode.effective (m : Nat) : Mode → Mode
  | .fixed f => if 10^1095 ≤ exactValue m then .shortest false else .fixed f
  | other => other

def Mode.zero : Mode → Text
  | .fixed f => NumberFormat.fixed [48] f
  | .precise exp f => either exp (f+1) (zeros (f+1)) 0
  | .shortest true => scientific [48] 0
  | .shortest false => [48]

def shortForm (exp : Bool) (r : Pair) := either exp 21 (decimal r.coefficient)
  (exponent r (order r.coefficient))

def layout (m : Nat) : Mode → Option Text
  | .fixed f => some (fixed (decimal (fixedCoeff m f)) f)
  | .precise exp f =>
    let r := significant m f
    some (either exp (f+1) (decimal r.coefficient) (exponent r f))
  | .shortest exp => (shortest? m).map (shortForm exp)

def Formatted (m : Nat) (s : Text) : Mode → Prop
  | .fixed f => ∃ ds, Fixed m f ds ∧ s = fixed ds f
  | .precise exp f => ∃ ds e, Precise m f ds e ∧ s = either exp (f+1) ds e
  | .shortest exp => ∃ ds e, Short m ds e ∧ s = either exp 21 ds e

def infinityText : Text := [73,110,102,105,110,105,116,121]
def nanText : Text := [78,97,78]

def render (k : Mode) : Number → Option Text
  | .nan => some nanText
  | .signed neg m =>
    if m.val = infinity then some (signed neg infinityText)
    else if m.val = 0 then some k.zero
    else (layout m.val (k.effective m.val)).map (signed neg)

def Spells (k : Mode) (s : Text) : Number → Prop
  | .nan => s = nanText
  | .signed neg m =>
    (m.val = infinity ∧ s = signed neg infinityText) ∨
    (m.val = 0 ∧ s = k.zero) ∨
    (0 < m.val ∧ m.val < infinity ∧
      ∃ ds, Formatted m.val ds (k.effective m.val) ∧ s = signed neg ds)

variable {m f : Nat} {k : Mode} {s : Text} {x : Number}

theorem fixed_threshold (m : Nat) :
    10^1095 ≤ exactValue m ↔ (10^21) * Decimal.scale ≤ units m := by
  have power : 10^1095 = 10^21 * 10^1074 := Nat.pow_add 10 21 1074
  rw [power,← subnormal_scaling,← Nat.mul_assoc]
  exact ⟨fun le => Nat.le_of_mul_le_mul_right le factor_positive,
    fun le => Nat.mul_le_mul_right factor le⟩

theorem Mode.Valid.effective (ok : k.Valid) (m : Nat) : (k.effective m).Valid := by
  cases k with
  | fixed f =>
    rw [Mode.effective]
    split
    · exact True.intro
    exact ok
  | precise _ _ | shortest _ => exact ok

theorem formatted (pos : 0 < m) (bound : m < infinity) (valid : k.Valid)
    (hit : layout m k = some s) : Formatted m s k := by
  cases k with
  | fixed f =>
    cases hit
    exact ⟨_,fixed_digits,rfl⟩
  | precise exp f =>
    cases hit
    exact ⟨_,_,precise_digits pos valid,rfl⟩
  | shortest exp =>
    change (shortest? m).map (shortForm exp) = some s at hit
    cases check : shortest? m with
    | none => rw [check] at hit;cases hit
    | some r =>
      rw [check] at hit
      cases hit
      exact ⟨_,_,short_digits pos bound check,rfl⟩

theorem spells (ok : k.Valid) (hit : render k x = some s) : Spells k s x := by
  cases x with
  | nan => cases hit;exact rfl
  | signed neg m =>
    rw [render] at hit
    split at hit
    next top => cases hit;exact .inl ⟨top,rfl⟩
    next finite =>
      split at hit
      next zero => cases hit;exact .inr (.inl ⟨zero,rfl⟩)
      next nonzero =>
        have pos := Nat.pos_of_ne_zero nonzero
        have bound := (Nat.eq_or_lt_of_le (Nat.le_of_lt_succ m.isLt)).resolve_left finite
        cases seen : layout m.val (k.effective m.val) with
        | none => rw [seen] at hit;cases hit
        | some ds =>
          rw [seen] at hit
          cases hit
          exact .inr (.inr ⟨pos,bound,_,formatted pos bound (ok.effective _) seen,rfl⟩)

theorem zero_sign (k : Mode) : render k .negZero = some k.zero ∧
    render k .posZero = some k.zero := ⟨rfl,rfl⟩

def Ready (out : Option Text) : Prop := ∃ s, out = some s

theorem precise_total (exp : Bool) (f : Nat) (x : Number) :
    Ready (render (.precise exp f) x) := by
  cases x with
  | nan => exact ⟨_,rfl⟩
  | signed _ m =>
    rw [render]
    split
    · exact ⟨_,rfl⟩
    split <;> exact ⟨_,rfl⟩
end JsProof.Test262.NumberFormat

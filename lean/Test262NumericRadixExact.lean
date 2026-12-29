import Test262NumericSpaces
import Test262Reflexivity

/-!
This profile records the precise radix and magnitude whose exact evaluation is required. It does not require arbitrary integer approximations to preserve equality.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumericRadix
open JsProof.Values JsProof.Values.Binary64
open NumericPrefix (Policy prescribed literal select digits Reads choose Call)
open NumericSpaces (checks Steps sequence entry)

/-- The sign is applied even when the magnitude is zero. -/
def signed (negative : Bool) (n : Nat) : Number :=
  Number.fromMagnitude negative (integerMagnitude n)

theorem signed_pos (n : Nat) : signed false n = Number.ofNat n := rfl

theorem signed_neg (n : Nat) : signed true n = (Number.ofNat n).negate := by
  rw [signed,Number.ofNat,Number.fromMagnitude,Number.fromMagnitude,
      dite_eq_left (integer_bound n),dite_eq_left (integer_bound n)]
  rfl

theorem rounded (neg : Bool) (small : n ≤ 2^53) : Decimal.Rounded neg n 1 (signed neg n) := by
  obtain ⟨lim,mag⟩ := integer_exact small
  have eq : Decimal.point 1 (integerMagnitude n) = n * Decimal.scale := by
    rw [Decimal.point,Nat.mul_one]
    exact mag
  have hi := Decimal.point_lt (d:=1) (by decide) (Nat.lt_succ_self (integerMagnitude n))
  rw [eq] at hi
  have yes := Decimal.select_nearest (by decide) lim (Nat.le_of_eq eq) hi
  have fit : Decimal.select (n * Decimal.scale) 1 (integerMagnitude n) = integerMagnitude n := by
    rw [Decimal.select]
    dsimp only
    rw [eq,Nat.sub_self]
    exact ite_eq_left (Or.inl (Nat.sub_pos_of_lt hi))
  rw [fit] at yes
  exact ⟨by decide,_,yes,rfl⟩

def radixOK (r : Nat) : Bool := decide (DynamicUnary.int32 (.ofNat r) = .ofNat r)

theorem through36 : checks radixOK 2 35 = true := by kernel_rfl

theorem int32_exact (lo : 2 ≤ r) (hi : r ≤ 36) :
    DynamicUnary.int32 (.ofNat r) = .ofNat r :=
  of_decide_eq_true ((NumericSpaces.checks_iff _ _ _).mp through36 r lo (Nat.lt_succ_of_le hi))

/-- One observation of parseInt(s,r) with a signed integral SameValue target. -/
structure Event where
  s : Text
  r : Nat
  neg : Bool
  n : Nat
  deriving Repr, DecidableEq, Lean.ToExpr

namespace Event

def call (e : Event) : Call := ⟨.integer,.text e.s,some (.number (.ofNat e.r))⟩

def Exact (e : Event) (p : Policy) : Prop :=
  ¬prescribed e.r e.n → p e.r e.n = some e.n

theorem literal_exact (e : Event) : e.Exact literal := fun _ => rfl

theorem selected (ok : Exact e p) : select p e.r e.n = some e.n := by
  cases NumericPrefix.exactDigits e.r e.n with
  | isTrue yes => exact NumericPrefix.select_exact yes
  | isFalse no => exact (NumericPrefix.select_option no).trans (ok no)

def Good (e : Event) :=
  2 ≤ e.r ∧ e.r ≤ 36 ∧ e.n ≤ 2^53 ∧ Objects.Strings.allowed e.s = true ∧
  let a := NumericText.sign (e.s.dropWhile NumericText.space)
  a.1 = e.neg ∧ a.2.length ≤ 1024 ∧
    ∃ t d, choose (.ofNat e.r) a.2 = some (e.r,t) ∧
      Reads e.r 0 0 t d ∧ d.count ≠ 0 ∧ d.value = e.n

theorem invocation (ok : Good e) (policy : Exact e p) :
    e.call.Effect p (signed e.neg e.n) := by
  obtain ⟨lo,hi,small,valid,neg,bound,t,d,ch,used,nz,n⟩ := ok
  have render : NumericPrefix.flat.codec.asText (.primitive (.text e.s)) = some (.normal e.s) := by
    change (if Objects.Strings.allowed e.s then some (Objects.Completion.normal e.s) else none) = _
    exact ite_eq_left valid
  apply NumericPrefix.Invoked.resume (s:=e.s) (t:=NumericPrefix.empty)
    (Objects.Strings.Coerced.value (Objects.Conversion.Exotic.run_iff.mp rfl) render)
  apply NumericPrefix.ReadNumber.integer (radix:=.ofNat e.r)
    (Objects.Strings.coerce_iff.mp rfl)
  rw [NumericPrefix.Integer]
  dsimp only
  rw [int32_exact lo hi,ch]
  refine ⟨bound,d,used,?_⟩
  rw [NumericPrefix.Numeric,ite_eq_right nz,n,neg]
  exact ⟨_,selected policy,rounded _ small⟩

theorem observed (ok : Good e) (policy : Exact e p) :
    e.call.eval p = some (signed e.neg e.n) :=
  Call.eval_iff.mpr (invocation ok policy)

end Event

end JsProof.Test262.NumericRadix

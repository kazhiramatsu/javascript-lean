import Test262UriSurrogatesInput

/-!
An inner table entry can be a surrogate itself. A high surrogate followed by anything but DC00 through DFFF cannot form a pair. A low surrogate cannot begin any pair. A prefix is allowed only when it is an ordinary code unit.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriSurrogates
open JsProof.Values JsProof.Objects
open UriCodec (Mode)
open UriReject (Ready Repeated)
open ErrorFamily (World)
open Arrays (maxLength slot)

inductive Shape where
  | unit
  | suffix (v : Nat)
  | prefixUnit (v : Nat)
  | table (chars : Text)
  deriving Repr, DecidableEq, Lean.ToExpr

def Shape.width : Shape → Nat
  | .table xs => xs.length
  | _ => 1

def num (n : Nat) := Objects.Value.primitive (.number (.ofNat n))

inductive Arguments : Shape → Nat → Nat → Text → Prop where
  | unit : Arguments .unit i 0 [i]
  | suffix : Arguments (.suffix v) i 0 [i,v]
  | prefixUnit : Arguments (.prefixUnit v) i 0 [v,i]
  | table (inside : j < xs.length)
    (read : StringUnits.DenseRead (array num xs) 1 j (num xs[j])) :
    Arguments (.table xs) i j [i,xs[j]]

def gap (v : Nat) := v < 65536 ∧ (v < 0xDC00 ∨ 0xE000 ≤ v)
instance decidableGap (v : Nat) : Decidable (gap v) := by unfold gap;infer_instance

def Shape.safe : Shape → Bool
  | .unit => true
  | .suffix v => decide (gap v)
  | .prefixUnit v => decide (v < 65536 ∧ UriEncode.ordinary v)
  | .table xs => decide (xs ≠ [] ∧ xs.length ≤ maxLength) && xs.all (fun v => decide (gap v))

theorem gap_at {xs : Text} (all : xs.all (fun v => decide (gap v)) = true)
    (inside : j < xs.length) : gap xs[j] := by
  induction xs generalizing j with
  | nil => cases inside
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at all
    cases j with
    | zero => exact all.1
    | succ _ => exact ih all.2 (Nat.lt_of_succ_lt_succ inside)

theorem no_trail (h : gap v) : UriEncode.NoPair u [v] := by
  apply UriEncode.no_pair_iff.mpr
  intro pair
  cases h.2 with
  | inl lt => exact Nat.not_lt_of_ge pair.2.2.1 lt
  | inr ge => exact Nat.not_lt_of_ge ge pair.2.2.2

theorem hazard (bad : ¬UriEncode.ordinary i) (h : gap v) (m : Mode) :
    UriEncode.Encodes m [i,v] .uriError :=
  UriEncode.unpaired bad (no_trail h) (Text.valid_singleton.mpr h.1)

structure Program where
  mode : Mode
  lo : Nat
  hi : Nat
  shape : Shape
  deriving Repr, DecidableEq, Lean.ToExpr

def Program.rows (a : Program) := a.hi-a.lo+1

def approved (a : Program) :=
  decide (0xD800 ≤ a.lo ∧ a.lo ≤ a.hi ∧ a.hi < 0xE000) && a.shape.safe

def Probe (a : Program) (i j : Nat) :=
  ∃ s, Arguments a.shape i j s ∧ Make s ∧ UriLiteral.Call (encoder a.mode) s .uriError

theorem produces {a : Shape} (safe : a.safe = true) (lo : 0xD800 ≤ i) (hi : i < 0xE000)
    (inside : j < a.width) (m : Mode) :
    ∃ s, Arguments a i j s ∧ Make s ∧ UriLiteral.Call (encoder m) s .uriError := by
  have bad : ¬UriEncode.ordinary i := fun h => Or.elim h (Nat.not_lt_of_ge lo) (Nat.not_le_of_lt hi)
  have small := Nat.lt_trans hi (by decide : 0xE000 < 65536)
  have stop : UriEncode.Encodes m [i] .uriError :=
    UriEncode.unpaired bad UriEncode.no_pair (fun _ h => nomatch h)
  cases a with
  | unit =>
    have eq : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ inside)
    subst j
    exact ⟨_,.unit,make_one small,encoded (make_one small).valid trivial stop⟩
  | suffix v =>
    have eq : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ inside)
    subst j
    have h := of_decide_eq_true (show decide (gap v) = true from safe)
    have c := make_two small h.1
    exact ⟨_,.suffix,c,encoded c.valid trivial (hazard bad h m)⟩
  | prefixUnit v =>
    have eq : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ inside)
    subst j
    rw [Shape.safe,decide_eq_true_eq] at safe
    have c := make_two safe.1 small
    exact ⟨_,.prefixUnit,c,encoded c.valid trivial (UriEncode.one safe.1 safe.2 stop)⟩
  | table xs =>
    rw [Shape.safe,Bool.and_eq_true,decide_eq_true_eq] at safe
    have h := gap_at safe.2 inside
    have c := make_two small h.1
    exact ⟨_,.table inside (indexed num safe.1.2 inside),c,encoded c.valid trivial (hazard bad h m)⟩

structure Covers (a : Program) : Prop where
  interval : 0xD800 ≤ a.lo ∧ a.lo ≤ a.hi ∧ a.hi < 0xE000
  safe : a.shape.safe = true
  probes : ∀ i, a.lo ≤ i → i ≤ a.hi → ∀ j, j < a.shape.width → Probe a i j

theorem approved_iff : approved a = true ↔ Covers a := by
  rw [approved,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun ok => ⟨ok.1,ok.2,fun _ lo hi _ inRange =>
    produces ok.2 (Nat.le_trans ok.1.1 lo) (Nat.lt_of_le_of_lt hi ok.1.2.2) inRange _⟩,
    fun ok => ⟨ok.interval,ok.safe⟩⟩

end JsProof.Test262.UriSurrogates

import Test262NumericSpacesLoop
import Test262NumericGuardsRun

/-!
The guarded parseFloat branch compares with strict equality. The parseInt assertions use SameValue. A bare self-comparison succeeds exactly for NaN.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumericSpaces
open JsProof.Values
open NumericPrefix (Policy Probe Expected Call)

abbrev Op := NumericPrefix.Op

def call (op : Op) (s : Text) : Call := ⟨op,.text s,none⟩

def compared (op : Op) (s tail : Text) : Probe :=
  ⟨call op (s ++ tail), .call (call op tail)⟩

def test (op : Op) (q : Probe) : Bool :=
  match op with
  | .floating => NumericGuards.Passes NumericPrefix.reject q
  | .integer => q.check NumericPrefix.reject

def Compared (op : Op) (q : Probe) (p : Policy) :=
  match op with
  | .floating => NumericGuards.Skips p q
  | .integer => q.Effect p

theorem compared_iff (op : Op) (q : Probe) :
    test op q = true ↔ ∀ p, Compared op q p := by
  cases op with
  | floating => exact ⟨fun h => NumericGuards.Skips.every (NumericGuards.skips_iff.mp h),
      fun h => NumericGuards.skips_iff.mpr (h NumericPrefix.reject)⟩
  | integer => exact ⟨fun h => Probe.every (Probe.checked.mp h),
      fun h => Probe.checked.mpr (h NumericPrefix.reject)⟩

def self (c : Call) : Bool :=
  match c.eval NumericPrefix.reject with
  | some n => !(n.strictEqual n)
  | none => false

theorem unequal_self (n : Number) : (!n.strictEqual n) = true ↔ n = .nan := by
  cases decEq n Number.nan with
  | isTrue h => cases h; exact ⟨fun _ => rfl,fun _ => rfl⟩
  | isFalse h =>
    rw [(Number.strictEqual_self n).mpr h]
    exact ⟨fun eq => (by cases eq),fun e => False.elim (h e)⟩

theorem self_iff (c : Call) : self c = true ↔ ∀ p, c.Effect p .nan := by
  constructor
  · intro h
    rw [self] at h
    split at h
    next v ok =>
      cases (unequal_self v).mp h
      exact NumericPrefix.Invoked.every (Call.eval_iff.mp ok)
    next => cases h
  · intro ok
    rw [self,Call.eval_iff.mpr (ok NumericPrefix.reject)]
    rfl

def triple (u : Text) : Text := u ++ u ++ u

def entry : List Text → Nat → Option Text
  | [],_ => none
  | u::_,0 => some u
  | _::us,i+1 => entry us i

theorem selected {us i s} (ok : entry us i = some s) :
    ∃ h : i < us.length, us[i] = s := by
  induction us generalizing i with
  | nil => cases ok
  | cons a us ih =>
    cases i with
    | zero => exact ⟨Nat.zero_lt_succ _,Option.some.inj ok⟩
    | succ i =>
      obtain ⟨h,e⟩ := ih ok
      exact ⟨Nat.succ_lt_succ h,e⟩

def row (op : Op) (us : List Text) (tail : Text) (i : Nat) : Bool :=
  match entry us i with
  | some u => test op (compared op u tail) &&
      test op (compared op (triple u) tail) && self (call op u)
  | none => false

def Row (op : Op) (us : List Text) (tail : Text) (i : Nat) : Prop :=
  ∃ u, entry us i = some u ∧ ∀ policy,
    Compared op (compared op u tail) policy ∧
    Compared op (compared op (triple u) tail) policy ∧ (call op u).Effect policy .nan

theorem row_iff (op : Op) (us : List Text) (tail : Text) (i : Nat) :
    row op us tail i = true ↔ Row op us tail i := by
  rw [row,Row]
  constructor
  · intro h
    split at h
    next u hit =>
      rw [Bool.and_eq_true,Bool.and_eq_true,compared_iff,compared_iff,self_iff] at h
      exact ⟨u,hit,fun p => ⟨h.1.1 p,h.1.2 p,h.2 p⟩⟩
    next => cases h
  · rintro ⟨u,hit,ok⟩
    rw [hit]
    change (_ && _ && _) = true
    rw [Bool.and_eq_true,Bool.and_eq_true]
    exact ⟨
      ⟨(compared_iff _ _).mpr (fun p => (ok p).1),
        (compared_iff _ _).mpr (fun p => (ok p).2.1)⟩,
        (self_iff _).mpr (fun p => (ok p).2.2)⟩

theorem Row.terminal (ok : Row op us tail i) (p : Policy) :
    ∃ h : i < us.length, (call op us[i]).eval p = some .nan := by
  obtain ⟨u,hit,good⟩ := ok
  obtain ⟨h,e⟩ := selected hit
  exact ⟨h,e.symm ▸ Call.eval_iff.mpr (good p).2.2⟩

end JsProof.Test262.NumericSpaces

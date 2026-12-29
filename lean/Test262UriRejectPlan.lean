import Test262UriRejectPair

/-!
The successful catch always continues. A loop that would append one character only on a failed catch tests the same short input on every successful iteration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriReject
open JsProof.Values
open UriCodec (Mode escape Malformed)

inductive Shape where
  | one (suffix : Text)
  | missingTail (count : Nat)
  | badByte (before : Nat) (suffix : Text) (high : Bool)
  deriving Repr,DecidableEq,Lean.ToExpr

structure Program where
  mode : Mode
  lo : Nat
  hi : Nat
  shape : Shape
  deriving Repr,DecidableEq,Lean.ToExpr

def Shape.first : Shape → Nat
  | .badByte _ _ true => 192
  | _ => 0

def Shape.count : Shape → Nat
  | .one _ => 1
  | .missingTail n => n
  | .badByte _ _ false => 128
  | .badByte _ _ true => 64

def Shape.ready : Shape → Bool
  | .one _ => true
  | .missingTail n => decide (0 < n ∧ n ≤ 9)
  | .badByte k s _ => Objects.Strings.allowed s && decide (k ≤ 2 ∧ s.length ≤ 6)

def Shape.input (b c : Nat) : Shape → Text
  | .one s => escape b ++ s
  | .missingTail _ => escape b
  | .badByte k s _ => compose b k c s

def Shape.check (m : Mode) (b : Nat) : Shape → Bool
  | .one s => rejected m (escape b ++ s)
  | .missingTail _ => rejected m (escape b)
  | .badByte k _ _ => broken b k

def Program.rows (a : Program) := a.hi-a.lo+1
def Program.test (a : Program) (b : Nat) := a.shape.check a.mode b
def approved (a : Program) : Bool :=
  decide (a.lo ≤ a.hi ∧ a.hi < 256) && a.shape.ready &&
    NumericSpaces.checks a.test a.lo a.rows

structure Covers (a : Program) : Prop where
  lo : a.lo ≤ a.hi
  hi : a.hi < 256
  ready : a.shape.ready = true
  all : ∀ b, a.lo ≤ b → b ≤ a.hi → a.test b = true

theorem Program.stop {a : Program} (lo : a.lo ≤ a.hi) : a.lo+a.rows = a.hi+1 := by
  rw [rows,← Nat.add_assoc,Nat.add_sub_of_le lo]

theorem approved_iff : approved a = true ↔ Covers a := by
  rw [approved,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,NumericSpaces.checks_iff]
  constructor
  · rintro ⟨⟨⟨lo,hi⟩,shape⟩,rows⟩
    rw [Program.stop lo] at rows
    exact ⟨lo,hi,shape,fun b h k => rows b h (Nat.lt_succ_of_le k)⟩
  · intro cover
    rw [Program.stop cover.lo]
    exact ⟨⟨⟨cover.lo,cover.hi⟩,cover.ready⟩,fun b h k => cover.all b h (Nat.le_of_lt_succ k)⟩

theorem Shape.rejects {s : Shape} (ready : s.ready = true) (ok : s.check m b = true)
    (lo : s.first ≤ c) (hi : c < s.first+s.count) :
    Reject m (s.input b c) := by
  cases s with
  | one => exact rejection ok
  | missingTail => exact rejection ok
  | badByte k t high =>
    rw [Shape.ready,Bool.and_eq_true,decide_eq_true_eq] at ready
    cases high with
    | true => exact pair m ok hi (.inr lo) ready.1 ready.2
    | false => exact pair m ok (Nat.lt_trans hi (by decide : 128 < 256)) (.inl hi) ready.1 ready.2

theorem Covers.rejects (ok : Covers a) (lo : a.lo ≤ b) (hi : b ≤ a.hi)
    (min : a.shape.first ≤ c) (max : c < a.shape.first+a.shape.count) :
    Reject a.mode (a.shape.input b c) :=
  Shape.rejects ok.ready (ok.all b lo hi) min max

theorem unchanged (c d b n : Nat) :
    Shape.input b c (.missingTail n) = Shape.input b d (.missingTail n) := rfl

end JsProof.Test262.UriReject

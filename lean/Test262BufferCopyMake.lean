import ObjectBufferLockCopy
import Test262BufferMoveLaws
import Test262BufferBrandLex

/-!
Factory evaluation with genuine shrink and grow operations on zero-initialized blocks. Host allocations succeed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferCopy
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers
open JsProof.Objects.Buffers.Lock
open JsProof.Objects.Buffers.Move
open JsProof.Objects.DataViews

inductive Maker where
  | fixed | resizable | shrunk | grown
  deriving Repr, DecidableEq, Lean.ToExpr

def Maker.name : Maker → String
  | .fixed => "fixed"
  | .resizable => "resizable"
  | .shrunk => "shrunk"
  | .grown => "grown"

def Maker.limit (n : Nat) : Maker → Option Nat
  | .fixed => none
  | .resizable | .shrunk => some (n * 2)
  | .grown => some n

def Sized (n : Nat) : Prop := n ≤ 255 ∧ (n / 2) * 2 = n

def Maker.initial (n : Nat) (id : Nat) : Maker → Bytes
  | .fixed | .resizable => zeros
  | .shrunk => (Resizable.resized id ⟨n * 2,n * 2,zeros⟩ n).data
  | .grown => (Resizable.resized id ⟨n / 2,n,zeros⟩ n).data

/-- The two resize paths start at twice and exactly half the live size respectively.
The size and caps fit safely in the exactly representable range. -/
inductive Made (n id : Nat) : Maker → Option Nat → Bytes → Prop where
  | fixed : Slots.create false n none = some (.array n none) → Made n id .fixed none zeros
  | resizable : Slots.create false n (some (n * 2)) = some (.array n (some (n * 2))) →
    Made n id .resizable (some (n * 2)) zeros
  | shrunk : Slots.create false (n * 2) (some (n * 2)) = some (.array (n * 2) (some (n * 2))) →
    Resizable.Resize id ⟨n * 2,n * 2,zeros⟩ n true (true,t) →
    Made n id .shrunk (some (n * 2)) t.data
  | grown : (n / 2) * 2 = n →
    Slots.create false (n / 2) (some n) = some (.array (n / 2) (some n)) →
    Resizable.Resize id ⟨n / 2,n,zeros⟩ n true (true,t) →
    Made n id .grown (some n) t.data

theorem allocate {n cap} (ok : n ≤ Option.getD cap n) (small : cap.getD n < 2^53) :
    Slots.create false n cap = some (.array n cap) := by
  rw [Slots.create,ite_eq_left (And.intro ok small)]
  rfl

theorem Maker.ready (m : Maker) (id : Nat) (ok : Sized n) :
    Made n id m (m.limit n) (m.initial n id) := by
  have small : n < 2^53 := Nat.lt_of_le_of_lt ok.1 (by decide)
  have larger : n * 2 < 2^53 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 2 ok.1) (by decide)
  have step : n ≤ n * 2 := by rw [Nat.mul_two]; exact Nat.le_add_right _ _
  have half : n / 2 ≤ n := calc
    n / 2 ≤ n / 2 * 2 := by rw [Nat.mul_two]; exact Nat.le_add_right _ _
    _ = n := ok.2
  cases m with
  | fixed => exact .fixed (allocate (Nat.le_refl _) small)
  | resizable => exact .resizable (allocate step larger)
  | shrunk => exact .shrunk (allocate (Nat.le_refl _) larger) (.transferred step)
  | grown => exact .grown ok.2 (allocate half small) (.transferred (Nat.le_refl _))

theorem Made.blank {n id m cap h} (ok : Made n id m cap h) (i : Nat) : h id i = 0 := by
  cases ok with
  | fixed | resizable => rfl
  | shrunk _ resized | grown _ _ resized =>
    cases resized with
    | transferred =>
      unfold Resizable.resized Resizable.copyPrefix
      dsimp only
      rw [ite_eq_left rfl]
      split <;> rfl

theorem Maker.geometry (m : Maker) (id n : Nat) :
    (live id n (m.limit n)).length = some n ∧
      (live id n (m.limit n)).view.buffer = id :=
  ⟨live_length _ _ _,rfl⟩

end JsProof.Test262.BufferCopy

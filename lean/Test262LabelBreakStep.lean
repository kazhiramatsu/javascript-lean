import Test262LabelBreakFirst
import Test262ForInOrderSetup
import NumberPrecision

/-!
The two non-index string properties are newly created and enumerable. The projected pristine prototype has no relevant enumerable key or inherited p1/p2. Use ordinary Get with the original object as receiver and require the addition to be exact in binary64.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LabelBreak
open GeneratorMeta (num ascii key V Store unpack repack)
open JsProof.Values (Text Number)
open Objects.ForIn (Walk still start sound)

structure Program where
  left : Nat
  right : Nat
  offset : Nat
  expected : Nat
  deriving Lean.ToExpr

def key₁ := ascii "p1"
def key₂ := ascii "p2"

def world (p : Program) : Store :=
  ⟨[ForInOrder.literal {prototype := some 1}
    [(key₁,num p.left),(key₂,num p.right)],{}],()⟩

theorem walk (p : Program) :
    Walk still (world p) (start 0) [key₁,key₂] (world p) :=
  sound (fuel := 5) rfl

def fetch (p : Program) (k : Text) :=
  Objects.get ForInOrder.inert (world p) 0 (.string k) (.object 0) 2

theorem read_left (p : Program) :
    Objects.Get ForInOrder.inert (world p) 0 (.string key₁) (.object 0) 2
      (.normal (num p.left),world p) := Objects.get_iff.mpr rfl

structure State where
  i : Option Text := none
  result : Nat
  deriving DecidableEq

def before (p : Program) : State := {result := p.offset}
def after (p : Program) : State := ⟨some key₁,p.offset + p.left⟩

def valid (n : Nat) := decide (n ≤ 2^53)

def body (p : Program) : TryForIn.Body State V := fun k s => do
  let assigned := {s with i := some k}
  let (.normal v,_) ← fetch p k | none
  let rhs := if k = key₁ then p.left else p.right
  guard (v = num rhs)
  let n := assigned.result + rhs
  guard (valid n)
  pure (TryFlow.restore (num n) (.stop (some "lbl") none,{assigned with result := n}))

theorem first_break {p} (ok : p.offset + p.left ≤ 2^53) :
    body p key₁ (before p) = some (.stop (some "lbl") (some (num (p.offset+p.left))),after p) := by
  have read : fetch p key₁ = some (.normal (num p.left),world p) :=
    Objects.get_iff.mp (read_left p)
  unfold body
  rw [read]
  dsimp only
  rw [ite_eq_left (Eq.refl key₁)]
  refine repack rfl ?_
  refine repack (x := ()) ?_ ?_
  · unfold guard
    rw [ite_eq_left rfl]
    rfl
  · refine repack (x := ()) ?_ rfl
    unfold guard
    rw [ite_eq_left (show valid ((before p).result + p.left) = true from decide_eq_true ok)]
    rfl

theorem add_units {i j : Nat} (small : i+j ≤ 2^53) :
    (Number.ofNat i).finiteUnits = some (false,i * 2^1074) ∧
    (Number.ofNat j).finiteUnits = some (false,j * 2^1074) ∧
    (Number.ofNat (i+j)).finiteUnits = some (false,i * 2^1074 + j * 2^1074) := by
  refine ⟨Number.natural_exact (Nat.le_trans (Nat.le_add_right i j) small),
    Number.natural_exact (Nat.le_trans (Nat.le_add_left j i) small),?_⟩
  rw [Number.natural_exact small,Nat.add_mul]

end JsProof.Test262.LabelBreak

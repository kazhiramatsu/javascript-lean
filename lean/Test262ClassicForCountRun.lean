import Test262ClassicForCellsCell
import Test262ClassicForProgress

/-!
A for loop with either let or const in its head. The counter z lives outside the loop and the sum is updated in the body. The operational rule and countdown track the last expression completion as well as both numeric cells.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassicForCount
open ClassicFor (Loop Countdown Execution Final skip)
open ClassicForCells (Cell)
open ForOf (Scalar)
open ForOf.Lexical (num)

def total (x z : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => total x z k + (x + (z+k))

def prior (x z : Nat) : Nat → Scalar
  | 0 => .undef
  | k+1 => .num (total x z (k+1))

def current (fixed : Bool) (x : Nat) : Nat → Cell
  | 0 => (Cell.start none fixed (num x)).copy
  | k+1 => (current fixed x k).copy

structure State where
  binding : Cell
  index : Nat
  sum : Nat

def start (fixed : Bool) (x z : Nat) : State := ⟨.start none fixed (num x),z,0⟩

def atStep (fixed : Bool) (x z k : Nat) : State :=
  ⟨current fixed x k,z+k,total x z k⟩

def next (s : State) : State := {s with binding := s.binding.copy}

def testing (limit : Nat) (s : State) : Objects.Value :=
  .primitive (.flag (decide (s.index < limit)))

def add (x : Nat) (s : State) : ForOf.Exit × State :=
  let value := s.sum + (x + s.index)
  (.normal (some (.num value)),{s with sum := value})

def loop (x limit : Nat) : Loop State :=
  ⟨skip,fun s => (.ok (),next s),fun s => (.ok (testing limit s),s),add x,
    fun s => (.ok (),{s with index := s.index+1})⟩

def result (fixed : Bool) (x z n : Nat) : Final State :=
  ⟨.test,.normal (some (prior x z n)),atStep fixed x z n⟩

def remaining (fixed : Bool) (x z n left : Nat) (v : Scalar) (s : State) : Prop :=
  ∃ k, k + left = n ∧ v = prior x z k ∧ s = atStep fixed x z k

theorem progress (fixed : Bool) (x z n : Nat) :
    Countdown (loop x (z+n)) [] (remaining fixed x z n) (result fixed x z n) := by
  constructor
  · rintro _ _ ⟨k,eq,rfl,rfl⟩
    change k = n at eq
    subst k
    have no : testing (z+n) (atStep fixed x z n) = .primitive (.flag false) := by
      change Objects.Value.primitive (.flag (decide (z+n < z+n))) = _
      rw [decide_eq_false (Nat.lt_irrefl _)]
    refine .no (a := testing (z+n) (atStep fixed x z n)) rfl ?_
    rw [no]
    rfl
  · rintro m _ _ ⟨k,eq,rfl,rfl⟩
    have step : k+1+m = n := by rw [Nat.succ_add];exact eq
    have lt : k < n := step ▸ Nat.le_add_right _ _
    have yes : testing (z+n) (atStep fixed x z k) = .primitive (.flag true) := by
      change Objects.Value.primitive (.flag (decide (z+k < z+n))) = _
      rw [decide_eq_true (Nat.add_lt_add_left lt z)]
    refine ⟨prior x z (k+1),atStep fixed x z (k+1),
      .loop (a := testing (z+n) (atStep fixed x z k)) (e := .normal (some (prior x z (k+1))))
        rfl ?_ rfl rfl rfl rfl,k+1,step,rfl,rfl⟩
    rw [yes]
    rfl

theorem execution (fixed : Bool) (x z n : Nat) :
    Execution (loop x (z+n)) [] (n+1) (start fixed x z) (result fixed x z n) :=
  (progress fixed x z n).cost (.ready rfl rfl) ⟨0,Nat.zero_add _,rfl,rfl⟩

end JsProof.Test262.ClassicForCount

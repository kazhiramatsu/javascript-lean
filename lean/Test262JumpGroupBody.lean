import Test262JumpGroupStack
import Test262JumpCatchBody
import Test262LabelBreakStep
import NumberOrder

/-!
Exact nonnegative Number counters. Undefined globals remain distinct from zero until their initializing assignment. Unreachable Test262Error stays in the action language so a lost continue cannot look successful.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.JumpGroup
open Values (Number Text)
open GeneratorMeta (num strict)
open TryFlow (restore)

inductive Atom where
  | undef
  | number (n : Nat)
  | thrownError (message : Text)

structure State where
  count : Nat := 0
  i : Option Nat := none
  j : Option Nat := none
  key : Option Text := none
  value : Option Objects.Value := none

abbrev Act := TryFlow.Action State Atom
abbrev Exit := TryFlow.Result Atom
abbrev Out := TryFlow.Outcome State Atom
abbrev Item := TryFlow.LabelledAction State Atom

inductive Name where
  | i | j
  deriving Lean.ToExpr

def read (x : Name) (s : State) :=
  match x with
  | .i => s.i
  | .j => s.j

def write (x : Name) (v : Nat) (s : State) :=
  match x with
  | .i => {s with i := some v}
  | .j => {s with j := some v}

def successor (i : Nat) : Option Nat :=
  if i < 2^53 then some (i+1) else none

theorem successor_iff {n v : Nat} :
    successor n = some v ↔ n+1 ≤ 2^53 ∧ v = n+1 := by
  unfold successor
  split
  · next h => exact ⟨fun e => ⟨h,(Option.some.inj e).symm⟩,fun ⟨_,e⟩ => congrArg some e.symm⟩
  · next h =>
    constructor
    · intro e;cases e
    · rintro ⟨le,_⟩;exact False.elim (h le)

theorem increment_exact {n v} (hit : successor n = some v) :
    (Number.ofNat n).finiteUnits = some (false,n * 2^1074) ∧
    (Number.ofNat v).finiteUnits = some (false,n * 2^1074 + 2^1074) := by
  obtain ⟨bound,rfl⟩ := successor_iff.mp hit
  obtain ⟨a,_,b⟩ := LabelBreak.add_units bound
  rw [Nat.one_mul] at b
  exact ⟨a,b⟩

/-- Supplying two Number operands to == selects IsStrictlyEqual. -/
theorem comparisons {m n : Nat} (a : m ≤ 2^53) (b : n ≤ 2^53) :
    (Number.ofNat m).lt (Number.ofNat n) = decide (m < n) ∧
    strict (num m) (num n) = decide (m = n) := by
  refine ⟨Number.natural_lt a b,Bool.eq_iff_iff.mpr ?_⟩
  rw [decide_eq_true_eq]
  exact JumpCatch.equal_iff a b

def sequence (first last : Act) : Act := fun s => do
  let (r,t) ← first s
  match r with
  | .normal none => last t
  | .normal (some v) => pure (restore v (← last t))
  | other => pure (other,t)

def bump (x : Name) (s : State) : Option State := do
  let v ← successor (← read x s)
  pure (write x v s)

def bumpI : Act := fun s => do
  let old ← s.i
  pure (.normal (some (.number old)),← bump .i s)

def count : Act := fun s => do
  let v ← successor s.count
  pure (.normal (some (.number s.count)),{s with count := v})

def resume (label : String) : Act := fun s => some (.next (some label) none,s)
def stop (label : String) : Act := fun s => some (.stop (some label) none,s)
def poison (message : Text) : Act := fun s => some (.thrown (.thrownError message),s)

def branch (x : Name) (n : Nat) (target : String) : Act := fun s => do
  let v ← read x s
  guard (v ≤ 2^53 ∧ n ≤ 2^53)
  let selected := if v = n then resume target else TryFlow.empty
  pure (restore .undef (← selected s))

def increment (target : String) (msg : Text) : Act :=
  sequence count (sequence (resume target) (poison msg))

theorem skips_follower (target : String) (last : Act) (s : State) :
    sequence (resume target) last s = some (.next (some target) none,s) := rfl

theorem continues {target ls} (known : target ∈ ls) (msg : Text) (s : State)
    (ok : s.count+1 ≤ 2^53) :
    TryLoop.adapt ls (increment target msg) s =
      some (.next none (some (.number s.count)),{s with count := s.count+1}) := by
  have hit : increment target msg s = some
      (.next (some target) (some (.number s.count)),{s with count := s.count+1}) := by
    unfold increment sequence count
    rw [successor_iff.mpr ⟨ok,rfl⟩]
    rfl
  have routed := TryLoop.routed (ls := ls) hit
  rw [TryLoop.route,ite_eq_left (TryLoop.receives_iff.mpr known)] at routed
  exact routed

end JsProof.Test262.JumpGroup

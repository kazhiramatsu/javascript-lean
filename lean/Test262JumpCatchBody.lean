import Test262JumpCatchRoute
import Test262TryFinallyCall
import Test262GeneratorMetaEval
import NumberPrecision

/-!
The body increments the Script counter, returns at equality and throws its payload otherwise. A thrown value initializes the catch parameter before the attempted transfer. The try statement fills an empty break or continue with undefined.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.JumpCatch
open GeneratorMeta (num V strict)
open Values (Number)

theorem no_negative_zero {n : Nat} (small : n ≤ 2^53) :
    Number.ofNat n ≠ Number.negZero := by
  intro h
  have pair := Number.natural_exact small
  rw [h] at pair
  cases pair

theorem equal_iff {i j} (a : i ≤ 2^53) (b : j ≤ 2^53) :
    strict (num i) (num j) = true ↔ i = j := by
  constructor
  · intro eq
    change Harness.strict (.number (.ofNat i)) (.number (.ofNat j)) = true at eq
    rcases Harness.different _ _ eq with same | ⟨_,z⟩ | ⟨z,_⟩
    · exact Number.natural_injective a b (Values.Datum.number.inj same)
    · exact False.elim (no_negative_zero b (Values.Datum.number.inj z))
    · exact False.elim (no_negative_zero a (Values.Datum.number.inj z))
  · rintro rfl
    exact (Harness.self (.number (.ofNat i))).mpr fun h =>
      Number.natural_not_nan i (Values.Datum.number.inj h)

structure State where
  x : Nat := 0
  y : Nat := 0
  caught : List V := []
  deriving DecidableEq

structure Program where
  continuing : Bool
  targeted : Bool
  limit : Nat
  payload : Nat
  expected : Nat
  deriving Lean.ToExpr

def Program.target (p : Program) := if p.targeted then some "FOR" else none

def bump (s : State) := {s with x := s.x+1}
def record (s : State) (x : V) := {s with caught := x::s.caught}

def protectedBody (p : Program) : TryFlow.Action State V := fun s =>
  let t := bump s
  if t.x ≤ 2^53 then
    if strict (num t.x) (num p.limit) then some (.returned .undef,t)
    else some (.thrown (num p.payload),t)
  else none

def transfer (p : Program) : TryFlow.Result V :=
  if p.continuing then .next p.target none else .stop p.target none

def handler (p : Program) : TryFlow.Handler State V := fun v t =>
  some (transfer p,record t v)

def iteration (p : Program) : TryFlow.Action State V :=
  TryFlow.run .undef (protectedBody p) (some (handler p)) none

theorem try_iff {p s out} :
    iteration p s = some out ↔
    TryFlow.Execution .undef (protectedBody p) (some (handler p)) none s out :=
  TryFlow.run_iff

theorem terminal {p s} (small : p.limit ≤ 2^53) (last : s.x+1 = p.limit) :
    iteration p s = some (.returned .undef,bump s) := by
  have bounded : (bump s).x ≤ 2^53 := Nat.le_trans (Nat.le_of_eq last) small
  have hit : protectedBody p s = some (.returned .undef,bump s) := by
    unfold protectedBody
    dsimp only
    rw [ite_eq_left bounded,ite_eq_left ((equal_iff bounded small).mpr last)]
  exact try_iff.mpr ⟨_,_,hit,.bypass rfl,.absent⟩

theorem intercepted {p s} (small : p.limit ≤ 2^53) (before : s.x+1 < p.limit) :
    iteration p s = some ((transfer p).fill .undef,record (bump s) (num p.payload)) := by
  have bounded : (bump s).x ≤ 2^53 := Nat.le_trans (Nat.le_of_lt before) small
  have hit : protectedBody p s = some (.thrown (num p.payload),bump s) := by
    unfold protectedBody
    dsimp only
    rw [ite_eq_left bounded,ite_eq_right (fun h => Nat.ne_of_lt before
      ((equal_iff bounded small).mp h))]
  exact try_iff.mpr (TryFlow.caught (e := transfer p) hit rfl)

end JsProof.Test262.JumpCatch

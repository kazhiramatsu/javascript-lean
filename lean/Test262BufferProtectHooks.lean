import ObjectBufferLockConversion
import ObjectDataViewIndex
import Test262BufferBrand

/-!
Model the two conversion hooks and the reentrant detach. A fixed-length resize cannot reach its conversion hook.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferProtect
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers
open JsProof.Objects.Buffers.Lock

inductive Effect where
  | valueOf | detach
  deriving Repr, DecidableEq

abbrev Log := List Effect

inductive Action where
  | resize | preserve | fixed
  deriving Repr, DecidableEq, Lean.ToExpr

def Action.name : Action → String
  | .resize => "resize"
  | .preserve => "transfer"
  | .fixed => "transferToFixedLength"

def raw (n : Nat) : Buffer := ⟨.array n none,false⟩
def held (n : Nat) : Buffer := ⟨.array n none,true⟩
def empty : Buffer := ⟨.detached none,false⟩

def measured (n : Nat) : Except Fault Nat :=
  match DataViews.toIndex (.ofNat n) with
  | .ok m => .ok m
  | .error _ => .error .range

def hook (n : Nat) (reenter : Bool) : Convert Log := fun b s => do
  let t := s ++ [.valueOf]
  if reenter then return (measured n,← detach b,t ++ [.detach])
  return (measured n,b,t)

/-- Only the fixed-length rejection path of resize is reached. -/
def command (a : Action) (b : Buffer) (convert : Convert Log) (s : Log) :
    Option (Answer × Log) :=
  match a with
  | .resize => if b.slots.limit.isNone then some (⟨b,.error .slot⟩,s) else none
  | .preserve => transfer .preserve b convert s
  | .fixed => transfer .fixed b convert s

def first (a : Action) : Convert Log :=
  match a with
  | .resize => fun b s => some (.ok 0,b,s)
  | _ => sameLength

def reason : Action → Fault
  | .resize => .slot
  | .preserve | .fixed => .immutable

def expected : Action → Log
  | .resize => []
  | .preserve | .fixed => [.valueOf]

theorem measured_small (h : n ≤ 65536) : measured n = .ok n := by
  have ok := DataViews.index_natural (n := n) (Nat.le_trans h (by decide))
  rw [measured,ok]

theorem initial_rejection (a : Action) (n : Nat) :
    command a (held n) (first a) [] = some (⟨held n,.error (reason a)⟩,[]) := by
  cases a <;> rfl

theorem second_rejection (a : Action) (n : Nat) (small : k ≤ 65536) :
    command a (held n) (hook k false) [] =
      some (⟨held n,.error (reason a)⟩,expected a) := by
  have step : hook k false (held n) [] = some (.ok k,held n,[.valueOf]) := by
    simp [hook,measured_small small]
  cases a with
  | resize => rfl
  | preserve => exact locked_after_conversion .preserve _ _ _ rfl step
  | fixed => exact locked_after_conversion .fixed _ _ _ rfl step

theorem rejects_after_value (n : Nat) (small : k ≤ 65536) :
    transfer .immutable empty (hook k false) [] =
      some (⟨empty,.error .detached⟩,[.valueOf]) ∧
    transfer .immutable (held n) (hook k false) [] =
      some (⟨held n,.error .immutable⟩,[.valueOf]) ∧
    transfer .immutable (raw n) (hook k true) [] =
      some (⟨empty,.error .detached⟩,[.valueOf,.detach]) := by
  refine ⟨detached_after_conversion .immutable empty _ _ (n := k) rfl ?_,
    locked_after_conversion .immutable (held n) _ _ (n := k) rfl ?_,
    detached_after_conversion .immutable (raw n) _ _ (n := k) rfl ?_⟩
  · change some (measured k,empty,[Effect.valueOf]) = _
    rw [measured_small small]
    rfl
  · change some (measured k,held n,[Effect.valueOf]) = _
    rw [measured_small small]
    rfl
  · change some (measured k,empty,[Effect.valueOf,Effect.detach]) = _
    rw [measured_small small]
    rfl

theorem first_locked (small : n ≤ 65536) :
    transfer .immutable (raw n) sameLength ([] : Log) =
      some (⟨empty,.ok (held n)⟩,[]) :=
  first_freeze n none [] (Nat.lt_of_le_of_lt small (by decide))

theorem zero_resize (n : Nat) (k : Convert Log) (s : Log) :
    command .resize (held n) k s = some (⟨held n,.error .slot⟩,s) := rfl

end JsProof.Test262.BufferProtect

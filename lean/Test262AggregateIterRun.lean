import Test262AggregateIterFailure
import Test262AggregateIterOrder
import Test262AggregateIterNumbers

/-!
Each closed failure check has a distinct source binding. Verify the expected constructor and actual callback prefix. The counter and order scenarios use separate harness profiles.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AggregateIter
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (text)
open ErrorCause (hidden)
open Assignment.Closing (Hooks)
open Keyed.Constructor (Reason nextKey doneKey valueKey)

structure Check where
  label : String
  code : Failure
  user : Bool
  deriving Repr, Lean.ToExpr

def correct (e : Check) := decide (e.code.user = e.user)
def success (e : Check) := Recorded e.code e.user

def id (i : Nat) := "case" ++ Nat.repr i

def consistent : List Check → Nat → Bool
  | [],_ => true
  | x::xs,i => decide (x.label = id i) && consistent xs (i+1)

inductive Series : List Check → Nat → Prop where
  | done : Series [] i
  | next {x : Check} : x.label = id i → success x → Series xs (i+1) → Series (x::xs) i

theorem checked (xs : List Check) (i : Nat) :
    (consistent xs i && xs.all correct) = true ↔ Series xs i := by
  induction xs generalizing i with
  | nil => exact ⟨fun _ => .done, fun _ => rfl⟩
  | cons x xs ih =>
    rw [consistent,List.all_cons,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
      decide_eq_true_eq,correct,decide_eq_true_eq,failure_iff]
    constructor
    · rintro ⟨⟨label,head⟩,first,rest⟩
      exact .next label first ((ih _).mp ((Bool.and_eq_true _ _).mpr ⟨head,rest⟩))
    · intro runs
      cases runs with
      | next label first rest =>
        obtain ⟨a,b⟩ := (Bool.and_eq_true _ _).mp ((ih _).mpr rest)
        exact ⟨⟨label,a⟩,first,b⟩

inductive Mode where
  | failures | array | order
  deriving DecidableEq, Repr, Lean.ToExpr

inductive Program where
  | failures (xs : List Check)
  | array (r : Reading)
  | order (act : Actions) (n : Nat)
  deriving Repr, Lean.ToExpr

def Program.mode : Program → Mode
  | .failures _ => .failures
  | .array _ => .array
  | .order .. => .order

def approved (mode : Mode) (p : Program) :=
  decide (p.mode = mode) &&
  match p with
  | .failures xs => consistent xs 1 && xs.all correct
  | .array r => r.ok
  | .order act n => orderOk act n

def Observed (mode : Mode) (p : Program) :=
  p.mode = mode ∧
  match p with
  | .failures xs => Series xs 1
  | .array r => r.Observed
  | .order act n => Ordered act n

theorem approved_iff : approved mode p = true ↔ Observed mode p := by
  unfold approved Observed
  rw [Bool.and_eq_true,decide_eq_true_eq]
  apply and_congr_right
  intro _
  cases p with
  | failures => exact checked _ _
  | array => exact reading_iff _
  | order => exact order_iff

end JsProof.Test262.AggregateIter

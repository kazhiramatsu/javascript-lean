import Test262JSONNamespaceRealm

/-! Zero-argument calls after resolution, or counting the names
returned by for-in. The two internal methods are checked independently.
Counting can invoke no loop body on the projected intrinsic chain. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONNamespace
open Objects

inductive Invocation where
  | call | construct
  deriving Repr, Lean.ToExpr

abbrev Invoke := Heap Nat → Outcome Nat Objects.Value

structure Internal where
  call : Option Invoke
  construct : Option Invoke

def Internal.slot (r : Internal) : Invocation → Option Invoke
  | .call => r.call
  | .construct => r.construct

def enter (r : Internal) (m : Invocation) (s : Heap Nat) : Outcome Nat Objects.Value :=
  match r.slot m with
  | none => (.typeError,s)
  | some f => f s

def jsonSlots : Internal := ⟨none,none⟩

theorem absent (r : Internal) (m : Invocation) (h : Heap Nat) (missing : r.slot m = none) :
    enter r m h = (.typeError,h) := by
  rw [enter,missing]

theorem not_invocable (m : Invocation) :
    IntrinsicType.globalShape "JSON" = some .object ∧
    jsonSlots.slot m = none ∧ enter jsonSlots m initial = (.typeError,initial) := by
  have noSlot : jsonSlots.slot m = none := by cases m <;> rfl
  exact ⟨rfl,noSlot,absent _ _ _ noSlot⟩

inductive ErrorKind where
  | typeError | rangeError
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Program where
  | rejects (m : Invocation) (expected : ErrorKind)
  | count (expected : Nat)
  deriving Repr, Lean.ToExpr

def increment : ForIn.Body Nat :=
  fun _ h => some {h with extra := h.extra + 1}

def check : Program → Bool
  | .rejects _ e => decide (e = .typeError)
  | .count n => decide (initial.extra = n)

def Verified (p : Program) : Prop :=
  Resolves ∧ match p with
    | .rejects m e =>
      IntrinsicType.globalShape "JSON" = some .object ∧ jsonSlots.slot m = none ∧
      enter jsonSlots m initial = (.typeError,initial) ∧ e = .typeError
    | .count n =>
      ForIn.Walk increment initial (ForIn.start id) [] initial ∧
      ∀ xs t, ForIn.Walk increment initial (ForIn.start id) xs t → t.extra = n

theorem check_iff (p : Program) : check p = true ↔ Verified p := by
  cases p with
  | rejects m e =>
    obtain ⟨kind,missing,error⟩ := not_invocable m
    exact ⟨fun ok => ⟨resolved,kind,missing,error,of_decide_eq_true ok⟩,
      fun proof => decide_eq_true proof.2.2.2.2⟩
  | count n =>
    have empty := quiet.no_visits increment
    constructor
    · intro ok
      refine ⟨resolved,empty,?_⟩
      intro xs t done
      rw [(quiet.only done).2]
      exact of_decide_eq_true ok
    · intro proof
      exact decide_eq_true (proof.2.2 [] initial empty)

theorem verified {p} (ok : check p = true) : Verified p := (check_iff p).mp ok

end JsProof.Test262.JSONNamespace

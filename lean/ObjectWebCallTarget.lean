import Lean.ToExpr

/-! ECMA-262 (2026) B.3.9, AssignmentTargetType, update and assignment
evaluation, ForIn/OfBodyEvaluation. The LHS is a normally completing
call. Its effects are kept, but the ordinary continuation, including a
possible ToNumeric, GetValue, RHS evaluation and PutValue, is skipped.
The host switch is normative optional. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.WebCallTarget

inductive Operator where
  | store | add | post | pre | forIn | forOf | andAssign
  deriving DecidableEq, Lean.ToExpr

inductive Kind where
  | simple | web | invalid
  deriving DecidableEq

def classify (enabled strict : Bool) (op : Operator) :=
  if enabled && !strict && op != .andAssign then Kind.web else .invalid

inductive Outcome (S : Type) where
  | early
  | normal (after : S)
  | referenceError (after : S)

variable {S A : Type}
abbrev Left (S A : Type) := S → A × S
abbrev Continue (S A : Type) := A → S → Outcome S

def evaluate (kind : Kind) (lhs : Left S A) (next : Continue S A) (s : S) : Outcome S :=
  match kind with
  | .invalid => .early
  | .web =>
    let (_,t) := lhs s
    .referenceError t
  | .simple =>
    let (v,t) := lhs s
    next v t

inductive Runs (lhs : Left S A) (next : Continue S A) (s : S) : Kind → Outcome S → Prop where
  | invalid : Runs lhs next s .invalid .early
  | web : lhs s = (v,t) → Runs lhs next s .web (.referenceError t)
  | simple : lhs s = (v,t) → Runs lhs next s .simple (next v t)

variable {kind : Kind} {lhs : Left S A} {next : Continue S A} {s : S} {r : Outcome S}

theorem evaluation_iff : evaluate kind lhs next s = r ↔ Runs lhs next s kind r := by
  constructor
  · intro ok
    subst r
    cases kind with
    | invalid => exact .invalid
    | web => exact .web (lhs := lhs) (s := s) (v := (lhs s).1) (t := (lhs s).2) rfl
    | simple => exact .simple (lhs := lhs) (s := s) (v := (lhs s).1) (t := (lhs s).2) rfl
  · intro ok
    cases ok with
    | invalid => rfl
    | web eq | simple eq => rw [evaluate,eq]

theorem strict_invalid (enabled : Bool) (op : Operator) :
    classify enabled true op = .invalid := by cases enabled <;> rfl

theorem disabled (strict : Bool) (op : Operator) :
    classify false strict op = .invalid := rfl

theorem logical_invalid (enabled strict : Bool) :
    classify enabled strict .andAssign = .invalid := by
  cases enabled <;> cases strict <;> rfl

theorem web {op : Operator} (legal : op ≠ .andAssign) :
    classify true false op = .web := by
  cases op <;> first | rfl | exact False.elim (legal rfl)

theorem skips {op : Operator} (legal : op ≠ .andAssign)
    (lhs : Left S A) (s : S) (next : Continue S A) :
    Runs lhs next s (classify true false op) (.referenceError (lhs s).2) := by
  rw [web legal]
  exact .web (lhs := lhs) (s := s) (v := (lhs s).1) (t := (lhs s).2) rfl

theorem unique {other : Outcome S} (a : Runs lhs next s kind r)
    (b : Runs lhs next s kind other) : r = other :=
  (evaluation_iff.mpr a).symm.trans (evaluation_iff.mpr b)

end JsProof.Objects.WebCallTarget

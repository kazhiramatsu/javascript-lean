import Init

/-!
Necessary grammar conditions from ECMA-262 (2025), §§8.6.4, 13.6, 13.13,
13.14 and 13.15.1. Each chain is projected onto just its top-level
short-circuit operators. A BitwiseORExpression contributes no operator
at that level. In particular, parentheses hide the inner trace.
-/

set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative

inductive Op where
  | andOp | orOp | nullish
  deriving Repr, DecidableEq

inductive Reason where
  | mixedLogical
  | unaryExponent
  | invalidAssignment
  deriving Repr, DecidableEq

inductive LogicalAnd : List Op → Prop where
  | atom : LogicalAnd []
  | append : LogicalAnd ops → LogicalAnd (ops ++ [.andOp])

inductive LogicalOr : List Op → Prop where
  | and : LogicalAnd ops → LogicalOr ops
  | append : LogicalOr lhs → LogicalAnd rhs → LogicalOr (lhs ++ .orOp :: rhs)

inductive Coalescing : List Op → Prop where
  | first : Coalescing [.nullish]
  | append : Coalescing ops → Coalescing (ops ++ [.nullish])

inductive ShortCircuit : List Op → Prop where
  | disjunction : LogicalOr ops → ShortCircuit ops
  | coalescing : Coalescing ops → ShortCircuit ops

def nullish : Op → Bool
  | .nullish => true
  | _ => false

def logical (op : Op) := !nullish op

def mixed (ops : List Op) := ops.any nullish && ops.any logical

theorem LogicalAnd.no_coalesce {ops} (h : LogicalAnd ops) : ops.any nullish = false := by
  induction h with
  | atom => rfl
  | append _ ih => rw [List.any_append, ih]; rfl

theorem LogicalOr.no_coalesce {ops} (h : LogicalOr ops) : ops.any nullish = false := by
  induction h with
  | and h => exact h.no_coalesce
  | append _ right ih =>
    rw [List.any_append, List.any_cons, ih, right.no_coalesce]
    rfl

theorem Coalescing.no_logical {ops} (h : Coalescing ops) : ops.any logical = false := by
  induction h with
  | first => rfl
  | append _ ih => rw [List.any_append, ih]; rfl

theorem ShortCircuit.separated {ops} (h : ShortCircuit ops) : mixed ops = false := by
  unfold mixed
  cases h with
  | disjunction h => rw [h.no_coalesce, Bool.false_and]
  | coalescing h => rw [h.no_logical, Bool.and_false]

/-- The left child of ** must be an UpdateExpression. A parenthesized
    unary expression is eligible, but a bare unary prefix is not. -/
inductive Base where
  | update
  | unary
  deriving Repr

inductive AssignmentTarget where
  | identifier
  | restricted
  | literal
  | call
  | optional
  | member
  deriving Repr

inductive TargetType where
  | simple | invalid
  deriving Repr, DecidableEq

def AssignmentTarget.classify (strict : Bool) : AssignmentTarget → TargetType
  | .identifier | .member => .simple
  | .restricted => if strict then .invalid else .simple
  | .literal | .call | .optional => .invalid

inductive Shape where
  | chain (ops : List Op)
  | power (base : Base)
  | logicalAssignment (target : AssignmentTarget)
  deriving Repr

/-- This is a projection of necessary productions and static restrictions.
    It does not assert that an arbitrary script with this trace is valid. -/
inductive Permitted (strict : Bool) : Shape → Prop where
  | chain : ShortCircuit ops → Permitted strict (.chain ops)
  | power : Permitted strict (.power .update)
  | assignment : target.classify strict = .simple →
      Permitted strict (.logicalAssignment target)

def violation (strict : Bool) : Shape → Option Reason
  | .chain ops => if mixed ops then some .mixedLogical else none
  | .power .unary => some .unaryExponent
  | .power .update => none
  | .logicalAssignment target =>
    if target.classify strict = .invalid then some .invalidAssignment else none

theorem violation_sound {strict shape reason} (h : violation strict shape = some reason) :
    ¬ Permitted strict shape := by
  intro ok
  cases ok with
  | chain allowed => rw [violation, allowed.separated] at h; cases h
  | power => cases h
  | assignment target => rw [violation, target] at h; cases h

end JsProof.Test262.Negative

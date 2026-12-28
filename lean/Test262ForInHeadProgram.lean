import Test262ForInHeadDual

/-!
Source assertions compare the values obtained from the body or
the retained binding. Empty scripts have separate postconditions for
a never-evaluated identifier target and for a hoisted var plus ASI.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForInHead
open JsProof.Values (Text)
open ForOf.Lexical (Atom Memory Answer globals load num destructured readVar)
open GeneratorMeta (ascii str)
open ForOf.Lexical (emptyLoop)

inductive Mode where
  | both | sloppy
  deriving Lean.ToExpr, DecidableEq

inductive Action where
  | count (lhs : Target) (rhs : Subject)
  | capture
  | setter
  deriving Lean.ToExpr

def observe : Action → Option (List Answer)
  | .count lhs rhs => counted lhs rhs
  | .capture => pattern
  | .setter => results

inductive Program where
  | compare (a : Action) (expected : List Answer)
  | skipped
  | asi (trailing : Option Atom)
  deriving Lean.ToExpr

def check : Program → Bool
  | .compare a qs => decide (observe a = some qs)
  | .skipped => decide (acquire .empty = some (.keys []))
  | .asi after => decide (acquire .null = some .stop ∧ emptyLoop after = some
      ⟨0,.normal (after.getD .undef),after.getD .undef⟩)

inductive Observed : Program → Prop
  | compare {a qs} : observe a = some qs → Observed (.compare a qs)
  | skipped : acquire .empty = some (.keys []) → Observed .skipped
  | asi {after : Option Atom} : acquire .null = some .stop →
      emptyLoop after = some ⟨0,.normal (after.getD .undef),after.getD .undef⟩ →
      Observed (.asi after)

theorem check_iff {p} : check p = true ↔ Observed p := by
  constructor
  · intro ok
    cases p with
    | compare => exact .compare (of_decide_eq_true ok)
    | skipped => exact .skipped (of_decide_eq_true ok)
    | asi after =>
      rw [check] at ok
      have h := of_decide_eq_true ok
      exact .asi h.1 h.2
  · intro ok
    cases ok with
    | compare ok => exact decide_eq_true ok
    | skipped ok => exact decide_eq_true ok
    | asi stopped result => exact decide_eq_true (And.intro stopped result)

end JsProof.Test262.ForInHead

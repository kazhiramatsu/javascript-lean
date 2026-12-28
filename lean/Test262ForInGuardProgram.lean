import Test262ForInGuardOwn
import Test262ForInScopeProbes

/-!
The no-throw paths use strict equality only on string or
undefined operands. The only calls to assert.sameValue in this
profile concern the exact counters.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForInGuard
open JsProof.Values (Text)
open GeneratorMeta (ascii key str Store)
open Objects.ForIn (run still Walk start Visible)
open ForOf.Lexical (Atom Answer Memory load globals num)
open Completions (Scalar)

inductive Nullish where
  | null | undef
  deriving Lean.ToExpr

def Nullish.input : Nullish → JsProof.Values.Datum
  | .null => .null
  | .undef => .undef

def head : Values.Datum → Option ForOf.Exit
  | .null | .undef => some (.stop none none)
  | _ => none

def hoisted : Memory := {outside := .initialized .undef}

/-- A break at the head is handled by the loop. It reaches neither
assignment to __key nor a catch clause. The body's var key is still
instantiated during global declaration instantiation. -/
def skipped (what : Nullish) : Option (ForOf.Exit × Answer) := do
  let transfer ← head what.input
  let .normal slot := transfer.finish | none
  let value ← load hoisted globals
  pure (.normal slot,value)

theorem nullish (what : Nullish) :
    skipped what = some (.normal (some .undef),.normal .undef) := by
  cases what <;> rfl

/-- The named function's only action is returning a fresh object.
It exposes no names to the surrounding environment. -/
def invoked (v : Scalar) : Option (Answer × Answer) := do
  let [prop] ← ForInScope.singleton (ascii "a") (.primitive v.datum) | none
  let ref := hoisted.outerWrite (ForInScope.text prop)
  let .normal current ← load ref globals | none
  let reached := hoisted.outerWrite current
  pure (.normal current,← load reached globals)

theorem copied (v : Scalar) :
    invoked v = some (.normal (str "a"),.normal (str "a")) := by
  rw [invoked,ForInScope.sole]
  rfl

inductive Program where
  | count (values : Triple Scalar) (queries : Triple Text) (wanted : Triple Nat)
  | empty (what : Nullish)
  | invoke (v : Scalar) (expected : Text)
  deriving Lean.ToExpr

def valid (result expected : Triple Nat) :=
  ForOf.sameNat result.first expected.first && ForOf.sameNat result.second expected.second &&
  ForOf.sameNat result.third expected.third

def check : Program → Bool
  | .count v qs wanted => (collect v qs).any (fun r => valid r wanted)
  | .empty what => decide (skipped what = some (.normal (some .undef),.normal .undef))
  | .invoke v wanted => decide (invoked v = some (.normal (ForInScope.text wanted),
      .normal (ForInScope.text wanted)))

inductive Observed : Program → Prop
  | count {v qs wanted result} :
      collect v qs = some result → valid result wanted = true → Observed (.count v qs wanted)
  | empty {what} : skipped what = some (.normal (some .undef),.normal .undef) →
      Observed (.empty what)
  | invoke {v wanted} :
      invoked v = some (.normal (ForInScope.text wanted),.normal (ForInScope.text wanted)) →
      Observed (.invoke v wanted)

theorem check_iff {p} : check p = true ↔ Observed p := by
  constructor
  · intro ok
    cases p with
    | count v qs wanted =>
      rw [check] at ok
      cases collected : collect v qs with
      | none => rw [collected] at ok; cases ok
      | some answer =>
        rw [collected] at ok
        exact .count collected ok
    | empty => exact .empty (of_decide_eq_true ok)
    | invoke => exact .invoke (of_decide_eq_true ok)
  · intro ok
    cases ok with
    | count run checked => rw [check,run]; exact checked
    | empty eq => exact decide_eq_true eq
    | invoke eq => exact decide_eq_true eq

end JsProof.Test262.ForInGuard

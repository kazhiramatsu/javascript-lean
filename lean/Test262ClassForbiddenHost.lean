import Test262ClassForbiddenSyntax

/-!
The unextended semantics uses an absent own caller property. A separate
parameter describes the optional legacy extension on a non-strict ordinary
function. Accessor observations here are stable, normal and free of side
effects on the Script. ECMA-262 17.1 alone does not require those properties.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Restricted
open Values

-- Abstract values distinguish every identity or numeric value used by the
-- conditionals and assertions. Only the single fresh Symbol is a sentinel.
inductive Answer where
  | sentinel
  | active
  | number (n : Nat)
  | other
  deriving Repr, DecidableEq

inductive Kind where
  | data
  | accessor
  deriving Repr, DecidableEq

inductive Own where
  | absent
  | present (kind : Kind) (configurable : Bool) (observed : Answer)
  deriving Repr, DecidableEq

def Own.configurable : Own → Bool
  | .absent => false
  | .present _ c _ => c

-- The ternary prevents lookup on Function.prototype in the absent case.
def Own.query : Own → Answer
  | .absent => .sentinel
  | .present _ _ v => v

-- Projection of the two forbidden extensions. Strict ordinary functions
-- have no own caller. An own caller read cannot return the current strict
-- method. Other strict function identities are observationally irrelevant.
def Own.Allowed (h : Own) (outerStrict activeStrict : Bool) : Prop :=
  (outerStrict = true → h = .absent) ∧ (activeStrict = true → h.query ≠ .active)

theorem Own.standard (outer method : Bool) : Allowed .absent outer method :=
  ⟨fun _ => rfl,fun _ eq => by cases eq⟩

def Change.assigned : Change → Option Nat
  | .leave => none
  | .value n | .getter n => some n

-- The guard permits only configurable own descriptors. The ordinary
-- DefineOwnProperty transition preserves that attribute. Getter and
-- data descriptors have separate states and the same numeric observation.
def Own.update (h : Own) (edit : Change) : Own :=
  match edit with
  | .leave => h
  | .getter n => .present .accessor h.configurable (.number n)
  | .value n => .present .data h.configurable (.number n)

def Indirect.updated (b : Indirect) (h : Own) : Own :=
  if h.configurable && b.enabled then h.update b.change else h

structure Execution where
  before : Own
  defined : Bool
  after : Own
  value : Answer
  compare : Bool
  distinguish : Bool
  deriving DecidableEq, Repr

def Indirect.execute (b : Indirect) (h : Own) : Execution :=
  let next := b.updated h
  let value := next.query
  ⟨h,h.configurable && b.enabled,next,value,h.configurable && b.verify,
    decide (value ≠ .sentinel)⟩

def Execution.Passed (r : Execution) (expected : Nat) : Prop :=
  (r.compare = true → r.value = .number expected) ∧
  (r.distinguish = true → r.value ≠ .active)

def Indirect.check (b : Indirect) : Bool :=
  !b.verify || (b.enabled && decide (b.change.assigned = some b.expected))

theorem Indirect.standard (b : Indirect) :
    b.execute .absent = ⟨.absent,false,.absent,.sentinel,false,false⟩ := rfl

theorem Indirect.preserves (b : Indirect) (h : Own) :
    (b.updated h).configurable = h.configurable := by
  rw [updated]
  split
  · cases b.change <;> rfl
  · rfl

theorem Indirect.no_leak (b : Indirect) {h : Own} (safe : h.query ≠ .active) :
    (b.execute h).value ≠ .active := by
  change (b.updated h).query ≠ .active
  rw [updated]
  split
  · cases b.change with
    | leave => exact safe
    | value | getter => intro eq; cases eq
  · exact safe

theorem Own.written {change : Change} {n : Nat} (ok : change.assigned = some n) (h : Own) :
    (h.update change).query = .number n := by
  cases change with
  | leave => cases ok
  | value | getter => cases ok; rfl

theorem Indirect.correct {b : Indirect} (ok : b.check = true)
    (h : Own) (safe : h.query ≠ .active) : (b.execute h).Passed b.expected := by
  refine ⟨?_,fun _ => b.no_leak safe⟩
  intro active
  change (h.configurable && b.verify) = true at active
  rw [Bool.and_eq_true] at active
  rw [check,active.2] at ok
  change (b.enabled && decide (b.change.assigned = some b.expected)) = true at ok
  rw [Bool.and_eq_true] at ok
  change (b.updated h).query = _
  rw [updated,active.1,ok.1]
  exact Own.written (of_decide_eq_true ok.2) h
end JsProof.Test262.Classes.Restricted

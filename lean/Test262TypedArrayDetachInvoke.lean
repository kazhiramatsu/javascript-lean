import Test262TypedArraySubarray

/-! Distinguish abrupt validation, an invalid comparator, delegation
to join, and an explicit species construction after both valueOf calls.
The checked dispatch is independent of all assertion expectations. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayDetach
open Objects TypedArrays TypedArrayBrands TypedArrayFamily TypedArrayStates

inductive Reason where
  | bounds | comparator | join | species (start stop : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

def Reason.effects (l : Layout) : Reason → List Action
  | .species a b => actions l a b
  | _ => []

def attempt (name : String) (a : Arguments) : Route → Option Reason
  | .validate => some .bounds
  | .comparator => if a.validComparator then some .bounds else some .comparator
  | .generic => if name = "toString" then some .join else none
  | .slot =>
    if name = "subarray" then
      match a with
      | .flagged x y => some (.species x y)
      | _ => none
    else none
  | _ => none

def result (name : String) (a : Arguments) : Option Reason :=
  (resolve .prototype name).bind fun e => attempt name a e.route

def Method (l : Layout) (name : String) (args : List V) (e : Entry) : Prop :=
  let h := projection l.kind .prototype (.named name)
  let k := TypedArrayProperties.propertyKey (.named name)
  (∀ callbacks : Calls Unit, Get callbacks h (address .prototype l.kind) k target 2
    (.normal (.object e.id),h)) ∧
  TypedArrayBrands.call (l.store .detached) (.object e.id) target args =
    enter (l.store .detached) target args e.route

def Delegated (l : Layout) : Prop :=
  ∃ e, resolve .prototype "join" = some e ∧ Method l "join" [] e ∧
    (l.store .detached).callable (.object e.id) = true ∧
    TypedArrayBrands.call (l.store .detached) (.object e.id) target [] = some (.fail .bounds)

theorem toString_join (l : Layout) : Delegated l := by
  let e : Entry := ⟨16,.prototype,"join",1,.validate⟩
  have found : resolve .prototype "join" = some e := rfl
  have link := inherited_method found l .detached []
  exact ⟨e,found,link,(method_flags _ found).1,link.2.trans (validate_first (detached l))⟩

inductive Throws (l : Layout) : String → Arguments → Route → Reason → Prop where
  | invalid : enter (l.store .detached) target (Arguments.values a) .validate = some (.fail .bounds) →
      Throws l name a .validate .bounds
  | compare : comparatorOK (l.store .detached) (Arguments.values a) = true →
      enter (l.store .detached) target (Arguments.values a) .comparator = some (.fail .bounds) →
      Throws l name a .comparator .bounds
  | uncallable : comparatorOK (l.store .detached) (Arguments.values a) = false →
      enter (l.store .detached) target (Arguments.values a) .comparator = some (.fail .comparator) →
      Throws l name a .comparator .comparator
  | delegate : enter (l.store .detached) target (Arguments.values a) .generic = none → Delegated l →
      Throws l "toString" a .generic .join
  | construct : SubarrayAttempt l x y →
      Throws l "subarray" (.flagged x y) .slot (.species x y)

variable {l : Layout} {name : String} {a : Arguments} {route : Route} {why : Reason}

theorem attempt_iff (align : l.offset % l.kind.bytes = 0) :
    attempt name a route = some why ↔ Throws l name a route why := by
  constructor
  · intro run
    cases route
    case validate => cases run;exact .invalid (validate_first (detached _))
    case comparator =>
      rw [attempt] at run
      have ok := comparator l .detached a
      cases valid : a.validComparator <;> rw [valid] at run <;> cases run
      · have bad := ok.trans valid
        exact .uncallable bad (by rw [enter,bad];rfl)
      · exact .compare (ok.trans valid) (sort_first (detached _) (ok.trans valid))
    case generic =>
      rw [attempt] at run
      split at run
      · rename_i matchName
        subst name;cases run
        exact .delegate rfl (toString_join l)
      · cases run
    case slot =>
      change (if name = "subarray" then
        match a with
        | .flagged x y => some (Reason.species x y)
        | _ => none
        else none) = some why at run
      split at run
      · rename_i isSub
        subst name
        cases a <;> cases run
        exact .construct (subarray l align _ _)
      · cases run
    all_goals cases run
  · intro done
    cases done with
    | invalid _ => rfl
    | @compare a _ ok _ => rw [attempt,← comparator l .detached a,ok];rfl
    | @uncallable a _ bad _ => rw [attempt,← comparator l .detached a,bad];rfl
    | delegate _ _ => rfl
    | construct _ => rfl

def Invoked (l : Layout) (name : String) (a : Arguments) (why : Reason) : Prop :=
  ∃ e, resolve .prototype name = some e ∧ Method l name (Arguments.values a) e ∧ Throws l name a e.route why

theorem result_iff (align : l.offset % l.kind.bytes = 0) :
    result name a = some why ↔ Invoked l name a why := by
  rw [result,Assign.bind_some_iff]
  constructor
  · rintro ⟨e,found,step⟩
    exact ⟨e,found,inherited_method found l _ _,(attempt_iff align).mp step⟩
  · rintro ⟨e,found,_,step⟩
    exact ⟨e,found,(attempt_iff align).mpr step⟩

theorem deterministic {other : Reason} (align : l.offset % l.kind.bytes = 0)
    (first : Invoked l name a why) (second : Invoked l name a other) : why = other :=
  Option.some.inj (((result_iff align).mpr first).symm.trans ((result_iff align).mpr second))

end JsProof.Test262.TypedArrayDetach

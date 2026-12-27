import Test262TypedArrayDetachRead
import Test262TypedArrayDetachInvoke

/-! The checks reduce one receiver per element kind. Soundness recovers
ordinary property lookup and call derivations for every corresponding
layout, including fixed and length-tracking views. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayDetach
open Objects TypedArrays TypedArrayBrands TypedArrayFamily TypedArrayStates TypedArrayInstances

def expectedValue (kind : Element) : Expected → V
  | .name => string kind.name
  | .sample => target
  | .buffer => .object bufferId
  | .numeric n => number n
  | .negativeZero => .primitive (.number .negZero)

def returned (kind : Element) : Getter → V
  | .buffer => .object bufferId
  | .tag => string kind.name
  | _ => number 0

def ReadValue (l : Layout) (g : Getter) (v : V) : Prop :=
  let h := projection l.kind .prototype g.key
  let k := TypedArrayProperties.propertyKey g.key
  ∀ fallback : Calls Unit,
    Get (TypedArrayInstances.dispatch (l.store .detached) fallback) h
      (address .prototype l.kind) k target 2 (.normal v,h)

theorem readValue (l : Layout) (g : Getter) : ReadValue l g (returned l.kind g) := by
  have got : enter (l.store .detached) target [] g.entry.route =
      some (.returned (returned l.kind g)) := by
    have run := invalid_get (detached l) g
    cases g <;> exact run
  exact inherited_getter got

theorem name_field (kind : Element) :
    own kind .constructor (.named "name") =
      some (.data (expectedValue kind .name) false false true) := rfl

-- Both flags are reset to false before the host call. Only the two
-- corresponding valueOf bodies can set them to true.
def update (s : Bool × Bool) : Action → Bool × Bool
  | .convert id _ => (s.1 || id == firstId, s.2 || id == secondId)
  | _ => s

def flags (l : Layout) (why : Reason) := (why.effects l).foldl update (false,false)

def asserted (args : Arguments) (why : Reason) : Bool :=
  match args with
  | .flagged .. => match why with
    | .species .. => true
    | _ => false
  | _ => true

theorem asserted_iff (l : Layout) (a : Arguments) (why : Reason) :
    asserted a why = true ↔
    ∀ x y, a = .flagged x y → flags l why = (true,true) := by
  cases a
  case flagged x y =>
    constructor
    · intro ok _ _ _
      cases why <;> try cases ok
      rw [flags,Reason.effects,conversions];rfl
    · intro ok
      have both := ok x y rfl
      cases why <;> try cases both
      rfl
  all_goals exact ⟨(fun _ _ _ bad => by cases bad),fun _ => rfl⟩

def verifyCall (name : String) (a : Arguments) (expected : ErrorName) : Bool :=
  match result name a with
  | none => false
  | some why => decide (expected = .typeError) && asserted a why

def checkProbe (kind : Element) : Probe → Bool
  | .same g expected => Properties.same (returned kind g) (expectedValue kind expected)
  | .raises name args expected => verifyCall name args expected

inductive Passes (l : Layout) : Probe → Prop where
  | same : returned l.kind g = expectedValue l.kind expected →
      ReadValue l g (expectedValue l.kind expected) → Passes l (.same g expected)
  | raises : Invoked l name a why →
      (∀ x y, a = .flagged x y → flags l why = (true,true)) →
      Passes l (.raises name a .typeError)

theorem probe_iff {l : Layout} {p : Probe} (align : l.offset % l.kind.bytes = 0) :
    checkProbe l.kind p = true ↔ Passes l p := by
  constructor
  · intro ok
    cases p with
    | same g e =>
      have matched := (Properties.same_iff _ _).mp ok
      exact .same matched (matched ▸ readValue l g)
    | raises name a e =>
      rw [checkProbe,verifyCall] at ok
      cases found : result name a with
      | none => rw [found] at ok;cases ok
      | some why =>
        rw [found] at ok
        obtain ⟨expected,checks⟩ := Bool.and_eq_true _ _ |>.mp ok
        cases of_decide_eq_true expected
        exact .raises ((result_iff align).mp found) ((asserted_iff _ _ _).mp checks)
  · intro proof
    cases proof with
    | same matched _ => exact (Properties.same_iff _ _).mpr matched
    | @raises name a why run flags =>
      rw [checkProbe,verifyCall,(result_iff align).mpr run]
      exact Bool.and_eq_true _ _ |>.mpr ⟨rfl,(asserted_iff l a why).mpr flags⟩

end JsProof.Test262.TypedArrayDetach

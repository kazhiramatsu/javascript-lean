import Test262DynamicOptionAdopt
import Test262DynamicOptionPair
import Test262DynamicOptionRequest

/-!
Read the shared namespace once per checked index. A false sameValue assertion throws from the user's handler. Its terminal rejection is observed by $DONE and cannot be mistaken for a passing test. Every admitted host order has the same observation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicOption.Load
open Values
open ModuleDynamic (returned)
open ModuleImportSpace (result)

def equal (actual expected : Number) : Bool :=
  Harness.same (.number actual) (.number expected)

def Program.evaluate (p : Program) (actual : Number) : Bool :=
  equal actual p.expected &&
    match p.form with
    | .both _ y => equal actual y
    | _ => true

structure Verified (p : Program) (actual : Number) : Prop where
  first : Harness.Returns (some true) (.number actual) (.number p.expected)
  second : ∀ path y, p.form = .both path y →
    Harness.Returns (some true) (.number actual) (.number y)

theorem verified {p n} (ok : Program.evaluate p n = true) : Verified p n := by
  rw [Program.evaluate,Bool.and_eq_true] at ok
  refine ⟨.sameValue ok.1,?_⟩
  intro path y eq
  have second := ok.2
  rw [eq] at second
  exact .sameValue second

inductive Route where
  | direct
  | adopt
  | pair
  deriving Repr, DecidableEq

def Form.route : Form → Route
  | .both .. => .pair
  | .awaiting => .adopt
  | _ => .direct

-- The final expression is the second then call except when the
-- terminal statement observes a get trap in the synchronous log.
def Form.result : Form → Async.Value
  | .logging .. => .scalar .undef
  | .both .. => .promise 6
  | _ => .promise 3

structure Observation where
  notices : List Async.Outcome
  unhandled : List Nat
  queueSize : Nat
  deriving Repr

def observation {α : Type} (s : Async.State α) (notices : List Async.Outcome) : Observation :=
  ⟨notices,s.unhandled,s.queue.length⟩

-- The two host bits respectively choose publication order and whether
-- both imports publish before the first element job. In the adoption
-- case the first bit controls publication before or after assimilation.
inductive Delivered (b early together : Bool) : Route → Observation → Prop where
  | direct {r} : ModuleJSON.settled b = some r → ModuleJSON.Reported b r →
      Delivered b early together .direct (observation r.state [r.notice])
  | adopt {s answer t} : Adopt.ready early = some s → Adopt.Adopted s →
      Adopt.after s b = some (answer,t) → Adopt.Reported b answer t →
      Delivered b early together .adopt (observation t.tasks [answer])
  | pair {p r} : Pair.ready early together = some p → Pair.Collected early p →
      Pair.after p b = some r → Pair.Reported b r →
      Delivered b early together .pair (observation r.state r.notices)

theorem delivered (b early together route) :
    ∃ out, Delivered b early together route out := by
  cases route with
  | direct =>
    obtain ⟨r,h,ok⟩ := ModuleJSON.reported b
    exact ⟨_,.direct h ok⟩
  | adopt =>
    obtain ⟨s,h,ok⟩ := Adopt.adopted early
    obtain ⟨r,t,step,final⟩ := Adopt.reported b h
    exact ⟨_,.adopt h ok step final⟩
  | pair =>
    obtain ⟨p,h,ok⟩ := Pair.scheduled early together
    obtain ⟨r,step,final⟩ := Pair.reported b h
    exact ⟨_,.pair h ok step final⟩

theorem Delivered.exact {b early together route out} (h : Delivered b early together route out) :
    out = ⟨[result b],[],0⟩ := by
  cases h with
  | direct _ done =>
    unfold observation
    rw [done.notice,done.quiet,done.completed]
    rfl
  | adopt _ _ _ done =>
    unfold observation
    rw [done.notice,done.quiet,done.empty]
    rfl
  | pair _ _ _ done =>
    unfold observation
    rw [done.calledOnce,done.quiet,done.empty]
    rfl

theorem once (p : Program) (n : Number) (early together : Bool) :
    Delivered (p.evaluate n) early together p.form.route ⟨[returned],[],0⟩ ↔
      p.evaluate n = true := by
  constructor
  · intro ok
    have eq := ok.exact
    cases value : p.evaluate n with
    | false => rw [value] at eq; cases eq
    | true => rfl
  · intro ok
    rw [ok]
    obtain ⟨out,step⟩ := delivered true early together p.form.route
    rw [step.exact] at step
    exact step

end JsProof.Test262.DynamicOption.Load

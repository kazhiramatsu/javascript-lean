import Test262ComputedAbruptConversion

/-!
An assert.throws observation preserves the heap produced by its callback.
Test262Error is identified by ordinary constructor lookup in that heap.
No normal completion or unsupported path counts as a throw.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.KeyAbrupt
open Values Objects

def Fault.detect (h : Store) : Fault → Option Expected
  | .typeError => some .typeError
  | .unbound x => if lowerName x then some .reference else none
  | .thrown v => if isHarnessError h (.throwValue v) then some .harness else none

inductive Matches (h : Store) : Fault → Expected → Prop where
  | typeError : Matches h .typeError .typeError
  | reference : Realm.names.contains x = false → Matches h (.unbound x) .reference
  | harness : HarnessException h (.throwValue v) → Matches h (.thrown v) .harness

theorem Fault.detected {h f expected} (ok : Fault.detect h f = some expected) :
    Matches h f expected := by
  cases f with
  | typeError => cases ok; exact .typeError
  | unbound x =>
    rw [detect] at ok
    split at ok
    · rename_i fresh
      cases ok; exact .reference (excludes_harness fresh)
    · cases ok
  | thrown v =>
    rw [detect] at ok
    split at ok
    · rename_i hit
      cases ok; exact .harness ((recognized_iff _ _).mp hit)
    · cases ok

-- The continuation includes any remaining primitive key conversion,
-- accessor installation, field registration and eventual initialization.
abbrev Continuation := Owner → Bool → Element → JSVal → Store → Option Evaluation

def Definition.attempt (s : Scope) (h : Store) (d : Definition) (k : Continuation) :
    Option Evaluation := do
  let result ← computed s h d.term
  result.continue (k d.owner d.isStatic d.element)

structure Observation where
  error : Expected
  events : List Event
  deriving Repr, DecidableEq

def Assertion.observe (s : Scope) (h : Store) (a : Assertion) :
    Option (Observation × Store) := do
  let out ← computed s h a.definition.term
  let .error fault := out.result | none
  let error ← fault.detect out.store
  if error = a.expected then return (⟨error,out.events⟩,out.store)
  none

def Satisfied (s : Scope) (h : Store) (a : Assertion) (o : Observation) (after : Store) :
    Prop :=
  o.error = a.expected ∧ ∃ fault out,
    computed s h a.definition.term = some out ∧
    out.result = .error fault ∧ Matches out.store fault o.error ∧
    out.events = o.events ∧ out.store = after ∧
    ∀ k, a.definition.attempt s h k = some out

theorem Assertion.satisfied {s h a o after} (ok : Assertion.observe s h a = some (o,after)) :
    Satisfied s h a o after := by
  rw [observe] at ok
  obtain ⟨out,ran,ok⟩ := splitBind ok
  cases result : out.result with
  | ok v => rw [result] at ok; cases ok
  | error fault =>
    rw [result] at ok
    obtain ⟨error,found,ok⟩ := splitBind ok
    split at ok
    · rename_i agreed
      cases ok
      refine ⟨agreed,fault,out,ran,result,Fault.detected found,rfl,rfl,?_⟩
      intro k
      rw [Definition.attempt,ran]
      exact out.short result _
    · cases ok

def observeAll (s : Scope) (h : Store) :
    List Assertion → Option (List Observation × Store)
  | [] => some ([],h)
  | a::as => do
    let (first,next) ← a.observe s h
    let (trace,final) ← observeAll s next as
    return (first::trace,final)

inductive Checked (s : Scope) : Store → List Assertion → List Observation → Store → Prop where
  | done : Checked s h [] [] h
  | next : Satisfied s h a o after → Checked s after tail trace last →
      Checked s h (a::tail) (o::trace) last

theorem checked {s h tests trace last} (ok : observeAll s h tests = some (trace,last)) :
    Checked s h tests trace last := by
  induction tests generalizing h trace with
  | nil => cases ok; exact .done
  | cons a rest ih =>
    rw [observeAll] at ok
    obtain ⟨⟨first,next⟩,firstRun,ok⟩ := splitBind ok
    obtain ⟨⟨tail,final⟩,others,ok⟩ := splitBind ok
    cases ok
    exact .next (Assertion.satisfied firstRun) (ih others)

theorem Checked.count {s h tests trace last} (ok : Checked s h tests trace last) :
    trace.length = tests.length := by
  induction ok with
  | done => rfl
  | next _ _ ih => exact congrArg Nat.succ ih

theorem Checked.expected {s h tests trace last} (ok : Checked s h tests trace last) :
    trace.map Observation.error = tests.map Assertion.expected := by
  induction ok with
  | done => rfl
  | next hit _ ih => rw [List.map_cons,List.map_cons,hit.1,ih]
end JsProof.Test262.Classes.KeyAbrupt

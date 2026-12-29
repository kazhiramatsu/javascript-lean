import Test262EntrySequenceCall

/-! Compare the parsed effects and data observations only after
running the abstract machine. Independently check the event order and
the final iterator slot, even on scripts with no event assertion. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.EntrySequence
open Objects
open Values (Text)
open Objects.Iteration
open Keyed.Constructor (End)

def eventsFor : Form → List Event
  | .labeled label => [.first label,.second label,.toKey label]
  | _ => []

def planned : List Branch → Nat → List Event
  | [],n => [.tick n]
  | arm :: more,n => .tick n :: (eventsFor arm.entry ++ planned more (n+1))

def messages (compare : Bool) (c : Code) (h : Store) : Bool :=
  match c.style,c.expected with
  | none,none => !compare
  | some r,some expected =>
    compare && decide (expected.length ≤ 4294967295) &&
      expected.all (fun text => decide (text.length ≤ 9007199254740991)) &&
      decide (h.extra.events.map (showEvent r) = expected)
  | _,_ => false

def replacedMethod (h : Store) : Option Bool := do
  let proto ← h.node arrayProto
  let .data (.object f) true false true ← proto.own token | none
  return f != valuesMethod

def checkOne (h : Store) (test : Text × Text) : Bool :=
  decide (Indexed.read h beginState.nodes.length (.string test.1) = some (string test.2))

def validate (compare : Bool) (c : Code) (out : End State) : Bool :=
  decide (out.phase = .complete) && decide (out.result = .normal (.object beginState.nodes.length)) &&
  !out.heap.extra.invalid && decide (out.heap.extra.counter = c.cases.length) &&
  decide (out.heap.extra.events = .opened :: planned c.cases 0) &&
  decide (replacedMethod out.heap = some (c.cases.any Branch.replace)) &&
  messages compare c out.heap && !c.checks.isEmpty && c.checks.all (checkOne out.heap)

def accepted (compare : Bool) (c : Code) : Bool :=
  match FromEntries.run (policy c) (24+8*c.cases.length) beginState src with
  | none => false
  | some out => validate compare c out

def Verified (compare : Bool) (c : Code) : Prop :=
  ∃ h : Store,
    FromEntries.Applied (policy c) beginState src
      ⟨.complete,.normal (.object beginState.nodes.length),h⟩ ∧
    h.extra.invalid = false ∧ h.extra.counter = c.cases.length ∧
    h.extra.events = .opened :: planned c.cases 0 ∧
    replacedMethod h = some (c.cases.any Branch.replace) ∧
    messages compare c h = true ∧ c.checks.isEmpty = false ∧
    ∀ check ∈ c.checks,
      Get (invoke c) h beginState.nodes.length (.string check.1) (.object beginState.nodes.length)
        h.nodes.length (.normal (string check.2),h)

theorem inspected {checks : List (Text × Text)} (c : Code)
    (ok : checks.all (checkOne h) = true) (has : check ∈ checks) :
    Get (invoke c) h beginState.nodes.length (.string check.1) (.object beginState.nodes.length)
      h.nodes.length (.normal (string check.2),h) := by
  induction checks with
  | nil => cases has
  | cons a tail ih =>
    rw [List.all_cons] at ok
    obtain ⟨one,more⟩ := Bool.and_eq_true_iff.mp ok
    cases has with
    | head => exact Indexed.get_data (of_decide_eq_true one) _
    | tail _ m => exact ih more m

theorem accepted_sound {compare : Bool} (ok : accepted compare c = true) : Verified compare c := by
  unfold accepted at ok
  cases ran : FromEntries.run (policy c) (24+8*c.cases.length) beginState src with
  | none => rw [ran] at ok;cases ok
  | some out =>
    rw [ran] at ok
    obtain ⟨stage,result,h⟩ := out
    change validate compare c ⟨stage,result,h⟩ = true at ok
    simp only [validate,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨p,q⟩,valid⟩,count⟩,events⟩,slot⟩,effects⟩,someChecks⟩,tests⟩ := ok
    cases p;cases q
    exact ⟨h,FromEntries.sound ran,valid,count,events,slot,effects,someChecks,
      fun _ has => inspected c tests has⟩

theorem observed_order {compare : Bool} (proved : Verified compare c)
    (actual : FromEntries.Applied (policy c) beginState src outcome) :
    outcome.heap.extra.events = .opened :: planned c.cases 0 := by
  obtain ⟨h,ran,_,_,events,_⟩ := proved
  cases ran.unique actual
  exact events

end JsProof.Test262.EntrySequence

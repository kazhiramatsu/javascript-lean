import ObjectTemporalObservedValidation

/-!
A defined scalar returned through the observer acquires a wrapper.
Its preferred ordinary conversion method is fetched and called once.
The undefined path has no wrapper. The string form records actual
harness labels, including the property and the conversion method.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 22000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Observed
open Objects.Temporal.Options (Field Step Group Measure ascii)
open Values (Number Text)

inductive Hint where
  | text | number
  deriving Repr, DecidableEq, Lean.ToExpr

def Hint.name : Hint → String
  | .text => "toString"
  | .number => "valueOf"

def preferred : Field → Hint
  | .roundingIncrement => .number
  | _ => .text

inductive Event where
  | read (key : Field)
  | getter (key : Field) (hint : Hint)
  | invoke (key : Field) (hint : Hint)
  deriving Repr, DecidableEq, Lean.ToExpr

def Event.label : Event → Text
  | .read key => ascii ("get options." ++ key.name)
  | .getter key hint => ascii ("get options." ++ key.name ++ "." ++ hint.name)
  | .invoke key hint => ascii ("call options." ++ key.name ++ "." ++ hint.name)

def observe (k : Field) : Entry → List Event
  | .absent => [.read k]
  | .natural _ | .text _ => [.read k,.getter k (preferred k),.invoke k (preferred k)]

def readAll (b : Bag) : List Field → Option (List Event)
  | [] => some []
  | k::ks => do
    let v ← fetch k b
    guard (item k v)
    let events ← readAll b ks
    return observe k v ++ events

inductive Reads (b : Bag) : List Field → List Event → Prop where
  | done : Reads b [] []
  | next : fetch k b = some v → item k v = true → Reads b ks events →
      Reads b (k::ks) (observe k v ++ events)

variable {b : Bag} {ks : List Field} {events : List Event}

theorem reads_iff : readAll b ks = some events ↔ Reads b ks events := by
  constructor
  · induction ks generalizing events with
    | nil =>
      intro ok
      cases ok
      exact .done
    | cons k ks ih =>
      intro ok
      obtain ⟨v,get,ok⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨_,valid,ok⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨tail,read,ok⟩ := Assign.bind_some_iff.mp ok
      cases ok
      by_cases good : item k v = true
      · exact .next get good (ih read)
      · simp [guard,good] at valid
  · intro proof
    induction proof with
    | done => rfl
    | next hit ok _ ih =>
      rw [readAll,hit]
      dsimp only [Bind.bind,Option.bind]
      rw [ok]
      dsimp only [guard,ite_true,Pure.pure,Option.bind]
      rw [ih]
      rfl

theorem Reads.unique {other : List Event} (x : Reads b ks events) (y : Reads b ks other) :
    events = other := Option.some.inj ((reads_iff.mpr x).symm.trans (reads_iff.mpr y))

def access : Event → Option Field
  | .read k => some k
  | _ => none

theorem Reads.order (proof : Reads b ks events) : events.filterMap access = ks := by
  induction proof with
  | done => rfl
  | @next k v ks rest _ _ _ ih =>
    cases v <;> exact congrArg (k :: ·) ih

theorem Reads.verified (proof : Reads b ks events) : ks.all (independent b) = true := by
  induction proof with
  | done => rfl
  | next hit ok _ ih => simp [independent,hit,ok,ih]

theorem Reads.observed (proof : Reads b ks events) (key : Field) (mem : key ∈ ks) :
    ∃ v, fetch key b = some v ∧ item key v = true := by
  induction proof with
  | done => cases mem
  | next found ok _ ih =>
    cases mem with
    | head => exact ⟨_,found,ok⟩
    | tail _ later => exact ih later

end JsProof.Objects.Temporal.Observed

import ObjectTemporalObservedFailure

/-!
An invalid option value can fail independently, even at the last
Get. Stop after converting that field. An unsupported encoding or a
missing required property has no rejection witness.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 22000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Observed
open Objects.Temporal.Options (Field Step Group Measure ascii)
open Values (Number Text)

def badValue (k : Field) (v : Entry) : Bool :=
  !item k v && match v with
  | .text s => decide (Options.read true s k = .outOfRange)
  | .natural n => decide (k = .roundingIncrement ∧ n ≤ 9007199254740991) &&
      (Increment.read (some (Number.ofNat n))).isNone
  | .absent => false

def supported (k : Field) (v : Entry) : Bool := item k v || badValue k v

variable {k : Field} {b : Bag} {v : Entry} {ks : List Field}
  {events : List Event} {bad : Field}

theorem invalid (h : badValue k v = true) : item k v = false := by
  unfold badValue at h
  cases ok : item k v with
  | false => rfl
  | true => rw [ok] at h; cases h

theorem supported_good (h : item k v = true) : supported k v = true := by
  rw [supported,h]; rfl

theorem supported_bad (h : badValue k v = true) : supported k v = true := by
  rw [supported,h,Bool.or_true]

inductive Early (b : Bag) : List Field → List Event → Field → Prop where
  | stop {k : Field} {v : Entry} {ks : List Field} : fetch k b = some v → badValue k v = true →
      Early b (k::ks) (observe k v) k
  | next {k : Field} {v : Entry} {ks : List Field} {events : List Event} {bad : Field} : fetch k b = some v → item k v = true →
      Early b ks events bad → Early b (k::ks) (observe k v ++ events) bad

def early (b : Bag) : List Field → Option (List Event × Field)
  | [] => none
  | k::ks => do
    let v ← fetch k b
    if badValue k v then return (observe k v,k)
    guard (item k v)
    let (log,bad) ← early b ks
    return (observe k v ++ log,bad)

theorem early_iff : early b ks = some (events,bad) ↔ Early b ks events bad := by
  constructor
  · induction ks generalizing events with
    | nil => intro impossible; cases impossible
    | cons k ks ih =>
      intro ok
      obtain ⟨v,read,out⟩ := Assign.bind_some_iff.mp ok
      by_cases fault : badValue k v = true
      · rw [ite_eq_left fault] at out
        cases out
        exact .stop read fault
      · rw [ite_eq_right fault] at out
        obtain ⟨_,checked,out⟩ := Assign.bind_some_iff.mp out
        obtain ⟨⟨_,_⟩,found,out⟩ := Assign.bind_some_iff.mp out
        cases out
        by_cases yes : item k v = true
        · exact .next read yes (ih found)
        · simp [guard,yes] at checked
  · intro proof
    induction proof with
    | stop read bad =>
      rw [early,read]
      dsimp only [Bind.bind,Option.bind]
      rw [ite_eq_left bad]
      rfl
    | next read good _ ih =>
      rw [early,read]
      dsimp only [Bind.bind,Option.bind]
      rw [ite_eq_right (fun h => Bool.noConfusion (good.symm.trans (invalid h))),good]
      dsimp only [guard,ite_true,Pure.pure,Option.bind]
      rw [ih]
      rfl

theorem Early.incomplete (h : Early b ks events bad) : readAll b ks = none := by
  induction h with
  | stop read fault =>
    rw [readAll,read]
    dsimp only [Bind.bind,Option.bind]
    rw [invalid fault]
    rfl
  | next read ok _ ih =>
    rw [readAll,read]
    dsimp only [Bind.bind,Option.bind]
    rw [ok]
    dsimp only [guard,ite_true,Pure.pure,Option.bind]
    rw [ih]
    rfl

theorem Early.stops (h : Early b ks events bad) :
    ∃ pre rest, ks = pre ++ bad::rest ∧ events.filterMap access = pre ++ [bad] := by
  induction h with
  | @stop k v ks _ _ => exact ⟨[],ks,rfl,by cases v <;> rfl⟩
  | @next k v _ _ _ _ _ _ ih =>
    obtain ⟨pre,rest,eq,trace⟩ := ih
    refine ⟨k::pre,rest,congrArg (k :: ·) eq,?_⟩
    cases v <;> exact congrArg (k :: ·) trace

end JsProof.Objects.Temporal.Observed

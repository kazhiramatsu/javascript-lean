import Test262TypedArrayUpdateDefine

/-! A single lexical descriptor binding may outlive subsequent
writes. Reading a field uses the original descriptor in that binding.
A later property lookup uses the current bytes. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayUpdate
open Objects
open TypedArrayIndex (Query Access Classified observed)
open TypedArrayWrite (Layout State)
open Values (Number Datum)

inductive Op where
  | query (q : Query)
  | capture (key : Key)
  | field (access : Access) (expect : Datum)
  | edit (key : Key) (event : Event) (expect : Verdict)
  deriving Repr, Lean.ToExpr

structure Frame where
  view : Image
  saved : Option Descriptor

def numeric (key : Key) : Option Number := do
  let .numeric n ← TypedArrayIndex.route key | none
  return n

theorem numeric_iff : numeric key = some n ↔ Classified key (.numeric n) := by
  constructor
  · intro ok
    obtain ⟨kind,route,rest⟩ := Assign.bind_some_iff.mp ok
    cases kind with
    | ordinary => cases rest
    | numeric => cases rest;exact TypedArrayIndex.classified_iff.mp route
  · intro ok;rw [numeric,ok.run];rfl

def step (r : Frame) : Op → Option Frame
  | .query q => do
    let n ← numeric q.key
    if observed q.access (r.view.own n) = some (.primitive q.expected) then return r else none
  | .capture key => do
    let n ← numeric key
    let d ← r.view.own n
    return {r with saved := some d}
  | .field access expect => do
    let d ← r.saved
    if observed access (some d) = some (.primitive expect) then return r else none
  | .edit key event expect => do
    let n ← numeric key
    let (answer,b) ← attempt r.view n r.saved event
    if answer = expect then return {r with view := b} else none

inductive Transition (c : Layout) (s : State S) (saved : Option Descriptor) :
    Op → State S → Option Descriptor → Prop where
  | read : TypedArrayIndex.Answers (c.snapshot s) q → Transition c s saved (.query q) s saved
  | capture : TypedArrayIndex.Own (c.snapshot s) s.heap key (some d) →
      Transition c s saved (.capture key) s (some d)
  | field : saved = some d → observed access (some d) = some (.primitive expect) →
      Transition c s saved (.field access expect) s saved
  | edit : Invoked c s key saved event expect t →
      Transition c s saved (.edit key event expect) t saved

variable {S : Type} {c : Layout} {s : State S} {r next : Frame}

theorem simulate (ok : Mirrors r.view c s) (ran : step r op = some next) :
    ∃ t, Transition c s r.saved op t next.saved ∧ Mirrors next.view c t := by
  cases op with
  | query q =>
    obtain ⟨n,route,last⟩ := Assign.bind_some_iff.mp ran
    split at last
    · rename_i observed
      cases last
      have tag := numeric_iff.mp route
      rw [ok.own] at observed
      exact ⟨s,.read ⟨n,tag,observed,TypedArrayIndex.no_lookup tag _⟩,ok⟩
    · cases last
  | capture key =>
    obtain ⟨n,route,last⟩ := Assign.bind_some_iff.mp ran
    obtain ⟨d,own,done⟩ := Assign.bind_some_iff.mp last
    cases done
    have shape := TypedArrayIndex.Own.numeric (a := c.snapshot s) (h := s.heap)
      (numeric_iff.mp route)
    rw [← ok.own,own] at shape
    exact ⟨s,.capture shape,ok⟩
  | field access expect =>
    obtain ⟨d,read,last⟩ := Assign.bind_some_iff.mp ran
    split at last
    · rename_i observed;cases last
      exact ⟨s,.field read observed,ok⟩
    · cases last
  | edit key event expect =>
    obtain ⟨n,route,tail⟩ := Assign.bind_some_iff.mp ran
    obtain ⟨⟨answer,b⟩,result,last⟩ := Assign.bind_some_iff.mp tail
    dsimp only at last
    split at last
    · rename_i equal
      cases equal;cases last
      obtain ⟨t,invoked,after⟩ := ok.attempt (numeric_iff.mp route) result
      exact ⟨t,.edit invoked,after⟩
    · cases last

end JsProof.Test262.TypedArrayUpdate

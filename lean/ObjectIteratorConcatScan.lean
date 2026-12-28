import ObjectIteratorConcatPrepare
import ObjectIteratorControlLaws
import ObjectIteratorMoves

/-!
ECMA-262 (2026) §27.1.3.2.1 step 3. Open one captured iterable
at a time. Exiting the inner repeat because of done can advance to
the next source immediately. Any thrown completion carries exactly
the heap of the failing operation. No return method lookup is made
when IteratorStepValue fails.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Iteration
open Values

namespace Concat
open Assignment.Closing (Hooks Closed close close_iff)
open Keyed.Constructor (Reason)
variable {S : Type}

open Helper (Cell Memory Segment Answer Request phase finish finishClose completed)
abbrev Chunk (S : Type) := List Input × Segment S

def project (r : Record) : Move × Memory S → Segment S
  | (.failed _ .typeError,t) => (.typeError,t)
  | (.failed _ (.thrown e),t) => (.throwValue e,t)
  | (.item v,t) => (.normal (some ⟨v,some r⟩),t)
  | (.exhausted,t) => (.normal none,t)

def first (ops : Hooks (Cell S)) (h : Memory S) (i : Input) : Option (Segment S) := do
  let (exit,t) ← openDirect ops i.receiver (.normal (.object i.method),h)
  match exit with
  | .normal r => return project r (← step ops true r t)
  | .typeError => return (.typeError,t)
  | .throwValue e => return (.throwValue e,t)

inductive First (ops : Hooks (Cell S)) (h : Memory S) (i : Input) : Segment S → Prop
  | failed (bad : Obtained ops i.receiver (.normal (.object i.method),h) (.typeError,t)) :
      First ops h i (.typeError,t)
  | thrown (bad : Obtained ops i.receiver (.normal (.object i.method),h) (.throwValue e,t)) :
      First ops h i (.throwValue e,t)
  | step (opened : Obtained ops i.receiver (.normal (.object i.method),h) (.normal r,t))
      (moved : Moved ops true r t out) : First ops h i (project r out)

def scan (ops : Hooks (Cell S)) : List Input → Memory S → Option (Chunk S)
  | [],h => some ([],.normal none,h)
  | i::is,h => do
    let (exit,t) ← first ops h i
    match exit with
    | .normal none => scan ops is t
    | .normal (some y) => return (is,.normal (some y),t)
    | .typeError => return ([],.typeError,t)
    | .throwValue e => return ([],.throwValue e,t)

inductive Scanned (ops : Hooks (Cell S)) : List Input → Memory S → Chunk S → Prop
  | endOfList : Scanned ops [] h ([],.normal none,h)
  | exhausted (stopped : First ops h i (.normal none,t)) (next : Scanned ops is t out) :
      Scanned ops (i::is) h out
  | yield (sent : First ops h i (.normal (some y),t)) :
      Scanned ops (i::is) h (is,.normal (some y),t)
  | failed (bad : First ops h i (.typeError,t)) : Scanned ops (i::is) h ([],.typeError,t)
  | thrown (bad : First ops h i (.throwValue e,t)) :
      Scanned ops (i::is) h ([],.throwValue e,t)

variable {ops : Hooks (Cell S)} {h t : Memory S} {i : Input} {is : List Input}
  {s : Segment S} {out : Chunk S} {r : Record}

theorem first_iff : first ops h i = some s ↔ First ops h i s := by
  constructor
  · intro ok
    obtain ⟨⟨exit,u⟩,opened,rest⟩ := Assign.bind_some_iff.mp ok
    cases exit with
    | typeError => cases rest;exact .failed (open_direct_iff.mp opened)
    | throwValue => cases rest;exact .thrown (open_direct_iff.mp opened)
    | normal recd =>
      obtain ⟨move,ran,eq⟩ := Assign.bind_some_iff.mp rest
      cases eq
      exact .step (open_direct_iff.mp opened) (step_iff.mp ran)
  · intro ok
    cases ok with
    | failed bad | thrown bad => exact Assign.bind_some_iff.mpr ⟨_,open_direct_iff.mpr bad,rfl⟩
    | step opened moved =>
      refine Assign.bind_some_iff.mpr ⟨_,open_direct_iff.mpr opened,?_⟩
      exact Assign.bind_some_iff.mpr ⟨_,moved.run,rfl⟩

theorem scan_iff : scan ops is h = some out ↔ Scanned ops is h out := by
  constructor
  · intro ok
    induction is generalizing h with
    | nil => cases ok;exact .endOfList
    | cons i is ih =>
      obtain ⟨⟨exit,u⟩,read,rest⟩ := Assign.bind_some_iff.mp ok
      cases exit with
      | typeError => cases rest;exact .failed (first_iff.mp read)
      | throwValue => cases rest;exact .thrown (first_iff.mp read)
      | normal y =>
        cases y with
        | none => exact .exhausted (first_iff.mp read) (ih rest)
        | some => cases rest;exact .yield (first_iff.mp read)
  · intro ok
    induction ok with
    | endOfList => rfl
    | exhausted stop _ ih => exact Assign.bind_some_iff.mpr ⟨_,first_iff.mpr stop,ih⟩
    | yield sent | failed sent | thrown sent =>
      exact Assign.bind_some_iff.mpr ⟨_,first_iff.mpr sent,rfl⟩

def advance (ops : Hooks (Cell S)) (is : List Input) (h : Memory S) (r : Record) :
    Option (Chunk S) := do
  let (move,t) ← step ops true r h
  match move with
  | .exhausted => scan ops is t
  | .item v => return (is,.normal (some ⟨v,some r⟩),t)
  | .failed atOp reason => return ([],project r (.failed atOp reason,t))

inductive Advanced (ops : Hooks (Cell S)) (is : List Input) (h : Memory S) (r : Record) :
    Chunk S → Prop
  | exhausted (stop : Moved ops true r h (.exhausted,u)) (later : Scanned ops is u result) :
      Advanced ops is h r result
  | yield (moved : Moved ops true r h (.item v,u)) :
      Advanced ops is h r (is,.normal (some ⟨v,some r⟩),u)
  | failed (bad : Moved ops true r h (.failed atOp reason,u)) :
      Advanced ops is h r ([],project r (.failed atOp reason,u))

theorem advance_iff : advance ops is h r = some out ↔ Advanced ops is h r out := by
  constructor
  · intro ok
    obtain ⟨⟨m,u⟩,ran,rest⟩ := Assign.bind_some_iff.mp ok
    cases m with
    | exhausted => exact .exhausted (step_iff.mp ran) (scan_iff.mp rest)
    | item => cases rest;exact .yield (step_iff.mp ran)
    | failed => cases rest;exact .failed (step_iff.mp ran)
  · intro ok
    cases ok with
    | exhausted stop later => exact Assign.bind_some_iff.mpr ⟨_,stop.run,scan_iff.mpr later⟩
    | yield moved | failed moved => exact Assign.bind_some_iff.mpr ⟨_,moved.run,rfl⟩

theorem first_error {atOp reason}
    (opened : Obtained ops i.receiver (.normal (.object i.method),h) (.normal r,t))
    {z : Memory S} (bad : Moved ops true r t (.failed atOp reason,z)) :
    Scanned ops (i::is) h ([],project r (.failed atOp reason,z)) := by
  cases reason with
  | typeError => exact .failed (.step opened bad)
  | thrown => exact .thrown (.step opened bad)

end Concat

end JsProof.Objects.Iteration

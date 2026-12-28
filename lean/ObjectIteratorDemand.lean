import ObjectIteratorMoves

/-!
Acquire once, then select the next available item. A positive skip
uses IteratorStep, not IteratorStepValue. A zero take limit invokes
IteratorClose with a non-throwing return before requesting any result.
Completion.normal none projects the helper's completed state after that
return. It does not allocate or inspect a user-visible result object.
ECMA-262 2025 §§27.1.4.2, 27.1.4.11.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Iteration
open Values

open Assignment.Closing (Hooks)
open Keyed.Constructor (Reason nextKey doneKey valueKey)

variable {S : Type}

def pull (ops : Hooks S) (r : Record) : Nat → Heap S → Option (Move × Heap S)
  | 0,h => step ops true r h
  | n+1,h => do
    let (status,t) ← step ops false r h
    match status with
    | .item _ => pull ops r n t
    | _ => return (status,t)

inductive Pulled (ops : Hooks S) (r : Record) :
    Nat → Heap S → Move × Heap S → Prop where
  | request {h out} (move : Moved ops true r h out) : Pulled ops r 0 h out
  | stop {h n out} (move : Moved ops false r h out) (halt : out.1.finished = true) :
      Pulled ops r (n+1) h out
  | skip {h n v t out} (move : Moved ops false r h (.item v,t))
      (rest : Pulled ops r n t out) : Pulled ops r (n+1) h out

variable {ops : Hooks S} {r : Record} {h z : Heap S} {n : Nat} {out other : Move × Heap S}

theorem Pulled.run (ok : Pulled ops r n h out) : pull ops r n h = some out := by
  induction ok with
  | request move => exact move.run
  | @stop _ _ out move halt =>
    rw [pull,move.run]
    obtain ⟨status,t⟩ := out
    cases status <;> first | rfl | cases halt
  | skip move _ ih => rw [pull,move.run]; exact ih

theorem pull_iff : pull ops r n h = some out ↔ Pulled ops r n h out := by
  refine ⟨?_,Pulled.run⟩
  induction n generalizing h with
  | zero => exact fun ok => .request (step_iff.mp ok)
  | succ n ih =>
    rw [pull]
    cases eq : step ops false r h with
    | none => intro bad; cases bad
    | some pair =>
      obtain ⟨status,t⟩ := pair
      cases status with
      | failed =>
        intro ok
        cases ok
        exact .stop (step_iff.mp eq) rfl
      | exhausted =>
        intro ok
        cases ok
        exact .stop (step_iff.mp eq) rfl
      | item v => exact fun ok => .skip (step_iff.mp eq) (ih ok)

theorem Pulled.unique (a : Pulled ops r n h out) (b : Pulled ops r n h other) :
    out = other := Option.some.inj (a.run.symm.trans b.run)

inductive Demand where
  | request (skip : Nat)
  | takeZero

def Move.exit : Move → Completion (Option Value)
  | .failed _ .typeError => .typeError
  | .failed _ (.thrown e) => .throwValue e
  | .exhausted => .normal none
  | .item v => .normal (some v)

abbrev Selection (S : Type) := Outcome S (Option Value)

def select (ops : Hooks S) (r : Record) (h : Heap S) :
    Demand → Option (Selection S)
  | .takeZero => Assignment.Closing.close ops h r.iterator (.normal none)
  | .request skip => do
    let (decision,t) ← pull ops r skip h
    return (decision.exit,t)

inductive Selected (ops : Hooks S) (r : Record) (h : Heap S) :
    Demand → Selection S → Prop where
  | close {out : Selection S}
      (closed : Assignment.Closing.Closed ops h r.iterator (.normal none) out) :
      Selected ops r h .takeZero out
  | request {n : Nat} {status t} (reached : Pulled ops r n h (status,t)) :
      Selected ops r h (.request n) (status.exit,t)

theorem select_iff {d : Demand} {result : Selection S} :
    select ops r h d = some result ↔ Selected ops r h d result := by
  cases d with
  | takeZero =>
    constructor
    · exact fun ok => .close (Assignment.Closing.close_iff.mp ok)
    · intro sel
      cases sel with
      | close c => exact Assignment.Closing.close_iff.mpr c
  | request k =>
    rw [select]
    constructor
    · cases got : pull ops r k h with
      | none => intro bad; cases bad
      | some pair =>
        obtain ⟨status,t⟩ := pair
        intro ok
        cases ok
        exact .request (pull_iff.mp got)
    · intro sel
      cases sel with
      | request reach => rw [reach.run]; rfl

theorem propagate {stage cause} (bad : Moved ops true r h (.failed stage cause,z)) :
    Selected ops r h (.request 0) ((Move.failed stage cause).exit,z) :=
  .request (.request bad)

theorem zero_limit {out : Selection S} :
    Selected ops r h .takeZero out ↔
    Assignment.Closing.Closed ops h r.iterator (.normal none) out := by
  constructor
  · intro ok; cases ok with | close c => exact c
  · exact Selected.close

end JsProof.Objects.Iteration

import ObjectIteratorZipFinish

/-!
Pure specialization of IteratorZip for dense immutable arrays.
Each live lane is a separate Array iterator. There are no accessors,
overridden methods, mutations or abrupt element reads. We retain
left-to-right next/done/value and reverse-order close events.
A close of an Array iterator only looks up a missing return method.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Iteration.Zip
open Values
open Assignment.Closing (Hooks Closed close close_iff)
open Keyed.Constructor (Reason)

variable {S : Type}

namespace Dense

structure Column where
  index : Nat
  items : List Value
  padding : Value

inductive Event where
  | step (id : Nat)
  | done (id : Nat) (exhausted : Bool)
  | get (id : Nat)
  | getReturn (id : Nat)
  deriving Repr, DecidableEq

inductive Verdict where
  | row (values : List Value)
  | done
  | mismatch
  deriving Repr, DecidableEq

structure Step where
  verdict : Verdict
  events : List Event

def present (i : Nat) (c : Column) := (atColumn c.items i).isSome

def read (i : Nat) (c : Column) := (atColumn c.items i).getD c.padding

def looks (c : Column) (last : Bool) := [Event.step c.index,Event.done c.index last]

def close (ids : List Nat) := ids.reverse.map Event.getReturn

def ids := List.map Column.index

def probe (i : Nat) : List Column → Step
  | [] => ⟨.done,[]⟩
  | c::cs =>
    if present i c then
      ⟨.mismatch,looks c false ++ close (ids (c::cs))⟩
    else
      let rest := probe i cs
      ⟨rest.verdict,looks c true ++ rest.events⟩

def Step.cons (v : Value) (events : List Event) (rest : Step) : Step :=
  let next := match rest.verdict with
    | .row vs => Verdict.row (v::vs)
    | answer => answer
  ⟨next,events ++ rest.events⟩

def retired (i : Nat) (c : Column) := decide (c.items.length < i)

def scan (mode : Mode) (i : Nat) : List Nat → List Column → Step
  | previous,[] => ⟨if previous.isEmpty then .done else .row [],[]⟩
  | previous,c::cs =>
    if present i c then
      let rest := scan mode i (previous ++ [c.index]) cs
      .cons (read i c) (looks c false ++ [.get c.index]) rest
    else
      match mode with
      | .shortest => ⟨.done,looks c true ++ close (previous ++ ids cs)⟩
      | .strict =>
        if previous.isEmpty then
          let rest := probe i cs
          ⟨rest.verdict,looks c true ++ rest.events⟩
        else
          ⟨.mismatch,looks c true ++ close (previous ++ ids cs)⟩
      | .longest =>
        let events := if retired i c then [] else looks c true
        .cons c.padding events (scan .longest i previous cs)

def step (mode : Mode) (i : Nat) (xs : List Column) := scan mode i [] xs

theorem close_no_value (j : Nat) (ids : List Nat) :
    Event.get j ∉ ids.map Event.getReturn := by
  induction ids with
  | nil => intro bad;cases bad
  | cons x xs ih =>
    intro bad
    cases bad with
    | tail _ bad => exact ih bad

theorem probe_no_value (i j : Nat) (xs : List Column) :
    Event.get j ∉ (probe i xs).events := by
  induction xs with
  | nil => intro bad;cases bad
  | cons c cs ih =>
    rw [probe]
    split
    · intro bad
      cases bad with
      | tail _ bad =>
        cases bad with
        | tail _ bad =>
          exact close_no_value _ _ bad
    · intro bad
      cases bad with
      | tail _ bad =>
        cases bad with
        | tail _ bad => exact ih bad

theorem stop_first {i c cs prev} (endHere : present i c = false) :
    scan .shortest i prev (c::cs) =
      ⟨.done,looks c true ++ ((ids cs).reverse ++ prev.reverse).map Event.getReturn⟩ := by
  rw [scan,endHere,close,List.reverse_append]
  rfl

theorem strict_failure {i c cs prev} (endHere : present i c = false)
    (advanced : prev.isEmpty = false) :
    scan .strict i prev (c::cs) =
      ⟨.mismatch,looks c true ++ ((ids cs).reverse ++ prev.reverse).map Event.getReturn⟩ := by
  rw [scan,endHere,close,List.reverse_append]
  simp only [Bool.false_eq_true,↓reduceIte,advanced]

end Dense

end JsProof.Objects.Iteration.Zip

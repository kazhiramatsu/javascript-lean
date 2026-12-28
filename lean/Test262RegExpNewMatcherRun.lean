import Test262RegExpNewMatcherInstall

/-! Two branches for re-invocation. A successful shadowing test
observes the returned object, the saved string, and the cumulative
count. The deletion test observes TypeError from the missing method
on the new RegExp. Neither test executes the new matcher. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpNewMatcher
open Objects
open Values (Text)
open StringScripts (World)
open RegExpIterator (Pattern)
open StringFlags (Realm prototype matchingKey)
open RegExpDisplay.Syntax (Grammar Printed Valid display)
open Objects.Strings.MatchCreation (Input)

structure Action where
  value : Input
  expected : Nat
  deriving Repr, Lean.ToExpr

inductive Program where
  | shadows (p : Pattern) (text : Text) (actions : List Action)
  | deletes (p : Pattern) (text expected : Text)
  deriving Repr, Lean.ToExpr

def count (h : World) (n : Nat) := Harness.same
  (.number (.ofNat (h.extra.count "count"))) (.number (.ofNat n))

def step (i fn obj : ObjectId) (s : Text) (r : Realm) (a : Action) : Option Realm := do
  let u ← assign r i a.value.value
  let (.normal (.object result),t) ← execute (.handler fn obj) u i s a.value.value | none
  if decide (result = obj ∧ t.heap.extra.read "arg" = some (.primitive (.text s))) &&
      count t.heap a.expected then some t else none

def Step (p : Pattern) (i fn obj : ObjectId) (s : Text) (r : Realm) (a : Action) (t : Realm) :=
  ∃ u, Assigned r i a.value.value u ∧
    Executed p (.handler fn obj) u i s a.value.value (.normal (.object obj)) t ∧
    t.heap.extra.read "arg" = some (.primitive (.text s)) ∧ count t.heap a.expected = true

theorem stepped (p : Pattern) (ok : step i fn obj s r a = some t) :
    Step p i fn obj s r a t := by
  obtain ⟨u,write,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,call,tail⟩ := Assign.bind_some_iff.mp rest
  split at tail
  next id last =>
    split at tail
    next pass =>
      cases tail
      obtain ⟨both,n⟩ := Bool.and_eq_true_iff.mp pass
      obtain ⟨rfl,seen⟩ := of_decide_eq_true both
      exact ⟨u,assigned write,executed p call,seen,n⟩
    next => cases tail
  next => cases tail

def run (i fn obj : ObjectId) (s : Text) : Realm → List Action → Option Realm
  | r,[] => some r
  | r,a :: tail => do run i fn obj s (← step i fn obj s r a) tail

inductive Runs (p : Pattern) (i fn obj : ObjectId) (s : Text) :
    Realm → List Action → Realm → Prop where
  | done : Runs p i fn obj s r [] r
  | next : Step p i fn obj s r a t → Runs p i fn obj s t tail u → Runs p i fn obj s r (a::tail) u

theorem runs (p : Pattern) (ok : run i fn obj s r as = some t) :
    Runs p i fn obj s r as t := by
  induction as generalizing r with
  | nil => cases ok;exact .done
  | cons a tail ih =>
    obtain ⟨u,first,rest⟩ := Assign.bind_some_iff.mp ok
    exact .next (stepped p first) (ih rest)

def typeCheck (expected : Text) :=
  Harness.same (.text (Assignments.ascii "function")) (.text expected)

def check : Program → Bool
  | .shadows p s as =>
    match install p with
    | some (.handler fn obj,i,r) =>
      !as.isEmpty && decide (r.heap.extra.count "count" = 0) && (run i fn obj s r as).isSome
    | _ => false
  | .deletes p s expected =>
    typeCheck expected &&
      match remove p with
      | some (i,r) =>
        match execute .deleted r i s .undef with
        | some (.typeError,_) => true
        | _ => false
      | none => false

inductive Verified : Program → Prop where
  | shadows : Installed p (.handler fn obj) i r → as ≠ [] → r.heap.extra.count "count" = 0 →
      Runs p i fn obj s r as t → Verified (.shadows p s as)
  | deletes : StringEdition.Listed .matchAll → typeCheck expected = true →
      Removed p i r → Executed p .deleted r i s .undef .typeError t →
      Verified (.deletes p s expected)

theorem verified (ok : check x = true) : Verified x := by
  cases x with
  | shadows p s as =>
    rw [check] at ok
    split at ok
    next fn obj i r start =>
      obtain ⟨both,ran⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨someAction,zero⟩ := Bool.and_eq_true_iff.mp both
      cases done : run i fn obj s r as with
      | none => rw [done] at ran;cases ran
      | some t =>
        exact .shadows (installed start) (by intro eq;rw [eq] at someAction;cases someAction) (of_decide_eq_true zero)
          (runs p done)
    next => cases ok
  | deletes p s expected =>
    rw [check] at ok
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    split at rest
    next i r start =>
      split at rest
      next t result =>
        exact .deletes (StringEdition.listed .matchAll) first (removed start) (executed p result)
      next => cases rest
    next => cases rest

end JsProof.Test262.RegExpNewMatcher

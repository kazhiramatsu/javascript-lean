import Test262SmDelegateLink

/-!
A finite series ends at its first truthy done and contains no unchecked suffix. Nested delegation suspends the same generator at each outer next. Recursion on n accounts separately for the child call at --n and the remaining iterations of the enclosing loop.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmDelegate
open Objects
open YieldDelegate
open Values (Text)

def complete : List Shape → Bool
  | [] => false
  | a::xs => if a.finished then xs.isEmpty else complete xs

inductive Collect (r : Route) (boxes : Nat) : Bool → Nat → List Shape → Nat → Prop where
  | last {first i a}
      (trace : Trace (supply r (i+boxes) a) () (r.start first) (receipt r first (i+boxes) a))
      (done : a.finished = true)
      (value : (receipt r first (i+boxes) a).outcome = .normal a.data) :
      Collect r boxes first i [a] (i+1+boxes)
  | next {first i a xs k}
      (trace : Trace (supply r i a) () (r.start first) (receipt r first i a))
      (active : a.finished = false)
      (same : (receipt r first i a).outcome = .yield r.record (i+4))
      (more : Collect r boxes false (i+1) xs k) : Collect r boxes first i (a::xs) k

theorem stopped {xs : List Shape} (ok : complete xs = true)
    (r : Route) (boxes : Nat) (first : Bool) (i : Nat) :
    Collect r boxes first i xs (i + xs.length + boxes) := by
  induction xs generalizing first i with
  | nil => cases ok
  | cons a xs ih =>
    rw [complete] at ok
    cases d : a.finished with
    | true =>
      rw [d] at ok
      cases xs with
      | nil => exact .last (supplied ..) d (finished r first (i+boxes) d).1
      | cons => cases ok
    | false =>
      rw [d] at ok
      rw [List.length_cons,← Nat.add_assoc,Nat.add_right_comm _ _ 1]
      exact .next (supplied ..) d (forwarded r first i d).1 (ih ok false _)

theorem Collect.exact {r boxes first i xs k} (proof : Collect r boxes first i xs k) :
    complete xs = true ∧ k = i + xs.length + boxes := by
  induction proof with
  | last _ done _ => rw [complete,done];exact ⟨rfl,rfl⟩
  | next _ active _ _ ih =>
    rw [complete,active,List.length_cons,← Nat.add_assoc,Nat.add_right_comm _ _ 1]
    exact ih

/-- Each wrapper returns the final data, constructing a fresh result after
    all the objects made by the inner stream. For a successful suspension
    the object identity is the same at every level (Collect.next). -/
inductive Through (base : Route) (xs : List Shape) : Nat → Nat → Prop where
  | first (proof : Collect base 0 true 0 xs k) : Through base xs 1 k
  | more (prior : Through base xs depth k)
      (step : Collect .direct depth true 0 xs (k+1)) :
      Through base xs (depth+1) (k+1)

theorem chained {xs : List Shape} (ok : complete xs = true) (r : Route) (n : Nat) :
    Through r xs (n+1) (xs.length+n) := by
  induction n with
  | zero =>
    rw [Nat.add_zero,← Nat.zero_add xs.length]
    exact .first (stopped ok r 0 true 0)
  | succ n ih =>
    have p := stopped ok .direct (n+1) true 0
    rw [Nat.zero_add] at p
    exact .more ih p

theorem Through.exact {r xs depth k} (runs : Through r xs depth k) :
    complete xs = true ∧ k+1 = xs.length+depth := by
  induction runs with
  | first p =>
    obtain ⟨done,eq⟩ := p.exact
    rw [eq,Nat.zero_add]
    exact ⟨done,rfl⟩
  | more _ _ ih => rw [ih.2];exact ⟨ih.1,rfl⟩

def terminal (v : Option Nat) : Shape := ⟨v,some true⟩
def produced (v : Nat) : Shape := ⟨some v,some false⟩
def stream (values : List Nat) (answer : Nat) :=
  values.map produced ++ [terminal (some answer)]

theorem stream_finishes (values : List Nat) (answer : Nat) :
    complete (stream values answer) = true := by
  induction values with
  | nil => rfl
  | cons _ _ ih => exact ih

inductive Style where
  | before | returned
  deriving Lean.ToExpr

def combine (style : Style) (head returnValue : Nat) (children remaining : List Nat) :=
  match style with
  | .before => head :: (children ++ remaining)
  | .returned => children ++ returnValue :: remaining

def countdown (style : Style) (returnValue : Nat) : Nat → List Nat
  | 0 => []
  | n+1 =>
    let prior := countdown style returnValue n
    combine style (n+1) returnValue prior prior

inductive Iterations (style : Style) (answer : Nat) : Nat → List Nat → Prop where
  | zero : Iterations style answer 0 []
  | step (child : Iterations style answer n ys)
      (delegated : Collect .direct 0 true 0 (stream ys answer) k)
      (resume : Iterations style answer n zs) :
      Iterations style answer (n+1) (combine style (n+1) answer ys zs)

theorem countdown_iff {style answer n xs} :
    countdown style answer n = xs ↔ Iterations style answer n xs := by
  constructor
  · rintro rfl
    induction n with
    | zero => exact .zero
    | succ n ih => exact .step ih (stopped (stream_finishes _ _) .direct 0 true 0) ih
  · intro steps
    induction steps with
    | zero => rfl
    | step _ _ _ one two => rw [countdown,← one,← two]

end JsProof.Test262.SmDelegate

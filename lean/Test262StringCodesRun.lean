import Test262StringCodesArguments

/-! A text assertion compares UTF-16 units. The harness checks thrown
Test262Error objects via their inherited constructor. Each succeeding
statement starts with the previous post-state. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringCodes
open Objects
open StringScripts (World getter)
open PrimitiveHome (key)

inductive Expected where
  | text (s : Values.Text)
  | rangeError | typeError | error
  deriving Repr, Lean.ToExpr

def observe (h : World) : Result → Expected → Bool
  | .text s,.text t => decide (s = t)
  | .rangeError,.rangeError | .typeError,.typeError => true
  | .thrown (.object i),.error =>
    match StringScripts.lookup h i (key "constructor") with
    | some (.normal (.object 5),_) => true
    | _ => false
  | _,_ => false

inductive Observed (h : World) : Result → Expected → Prop where
  | text : Observed h (.text s) (.text s)
  | range : Observed h .rangeError .rangeError
  | invalid : Observed h .typeError .typeError
  | error : Get getter h i (key "constructor") (.object i) 3 (.normal (.object 5),t) →
      Observed h (.thrown (.object i)) .error

theorem observed (ok : observe h result expected = true) : Observed h result expected := by
  unfold observe at ok
  split at ok
  next => cases of_decide_eq_true ok;exact .text
  next => exact .range
  next => exact .invalid
  next =>
    split at ok
    next hit => exact .error (StringScripts.lookup_iff.mp hit)
    next => cases ok
  next => cases ok

abbrev Program := List (Call × Expected)

def run (h : World) : Program → Option World
  | [] => some h
  | (c,want) :: xs => do
    let (result,t) ← invoke h c
    if observe t result want then run t xs else none

inductive Ran : World → Program → World → Prop where
  | done : Ran h [] h
  | step : Invoked h c (r,t) → Observed t r want → Ran t xs u →
      Ran h ((c,want) :: xs) u

theorem ran (ok : run h xs = some u) : Ran h xs u := by
  induction xs generalizing h with
  | nil => cases ok; exact .done
  | cons pair xs ih =>
    obtain ⟨c,want⟩ := pair
    rw [run] at ok
    obtain ⟨⟨r,t⟩,first,rest⟩ := Assign.bind_some_iff.mp ok
    dsimp only at rest
    split at rest
    next valid => exact .step (invoked first) (observed valid) (ih rest)
    next => cases rest

def check (p : Program) := (run initial p).isSome

def Verified (p : Program) := ∃ t, Ran initial p t

theorem verified (ok : check p = true) : Verified p := by
  cases e : run initial p with
  | none => rw [check,e] at ok; cases ok
  | some t => exact ⟨t,ran e⟩

end JsProof.Test262.StringCodes

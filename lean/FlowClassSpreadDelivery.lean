import FlowClassSpreadJoin
import Test262Spread

/-! An apply form copies the values before invocation. Array literals do
    not invoke a function. Preserve the separate assertion sequence for
    reuse by a parent constructor on its received argument list. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.SpreadScripts.SpreadFlow
open Flow (Runs)
open Flow.Linear (Cell machine expansion effect runs_iff sequence)
open JsProof.Spread (End Access)

variable {s t : State} {c : Cursor} {env : Setup}

def copy : List Nat → Command (List Nat)
  | [] => .done []
  | x::xs =>
    (.done x : Command Nat).bind fun first =>
    (copy xs).bind fun rest => .done (first::rest)

theorem copy_effect (xs : List Nat) (w : World) :
    effect (copy xs) w = some (copyElements xs,w) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change effect ((copy xs).bind fun rest => .done (x::rest)) w =
      some (x :: copyElements xs,w)
    rw [sequence,ih]
    rfl

def deliver (form : Form) : Command (Option (List Nat)) :=
  .read fun w =>
  match w.1.failure, form with
  | some _,_ | _,.array => .done none
  | none,.apply => (copy w.1.items).bind fun args => .done (some args)
  | none,.call | none,.construct => .done (some w.1.items)

theorem delivery (form : Form) (s : State) (c : Cursor) :
    effect (deliver form) (s,c) = some (delivered form s,s,c) := by
  rw [deliver,effect]
  unfold delivered
  cases s.failure <;> cases form <;> try rfl
  change effect ((copy s.items).bind fun args => .done (some args)) (s,c) =
    some (some (copyElements s.items),s,c)
  rw [sequence,copy_effect]
  rfl

def tests (args : List Nat) : List Test → Command Bool
  | [] => .done true
  | test::tail =>
    .read fun w =>
      if test.observe w.1 args then tests args tail else .done false

theorem test_effect (s : State) (args : List Nat) (body : List Test) (c : Cursor) :
    effect (tests args body) (s,c) = some (body.all (Test.observe s args),s,c) := by
  induction body with
  | nil => rfl
  | cons test tail ih =>
    rw [tests,effect,List.all_cons]
    cases test.observe s args with
    | false => rfl
    | true => exact ih

def assess (form : Form) : Goal → Command Bool
  | .raises e => .read fun w => .done (decide (w.1.failure = some e))
  | .returns body bump count =>
    (deliver form).bind fun
      | none => .done false
      | some args => (tests args body).bind fun success =>
        if success then .done (decide (0 + bump = count)) else .done false

theorem assessed (form : Form) (s : State) (goal : Goal) (c : Cursor) :
    effect (assess form goal) (s,c) = some (goal.check form s,s,c) := by
  cases goal with
  | raises => rfl
  | returns body bump count =>
    rw [assess,sequence,delivery,Goal.check]
    cases delivered form s with
    | none => rfl
    | some args =>
      change effect ((tests args body).bind fun success =>
        if success then .done (decide (0+bump = count)) else .done false) (s,c) =
          some (body.all (Test.observe s args) && decide (0+bump = count),s,c)
      rw [sequence,test_effect]
      cases body.all (Test.observe s args) <;> rfl

theorem delivered_values {form args} :
    Runs machine (deliver form) (s,c) (some args) (s,c) ↔
    s.failure = none ∧ form ≠ .array ∧ args = s.items := by
  rw [runs_iff,delivery,Option.some.injEq,Prod.mk.injEq,and_iff_left rfl,delivered_iff]

theorem failed_delivery {e} (bad : s.failure = some e) (form : Form) (c : Cursor) :
    Runs machine (deliver form) (s,c) none (s,c) :=
  runs_iff.mpr (by rw [delivery,no_delivery bad])

end JsProof.Test262.SpreadScripts.SpreadFlow

import Test262StringIterationStep

/-! Suspended String iterators in two fresh realms. The brand tested
by GeneratorValidate is a common String, not a realm-specific prototype.
Each registered identity has the suspended cursor of a String generator.
The closure has no user calls between suspension points. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.StringIteratorForeign
open Objects
open Objects.Strings.Iteration
open StringIteration (initial Frame install start observed)
open StringScripts (World getter)
open Values (Text Datum)

inductive Side where
  | home | guest
  deriving DecidableEq

structure Ref where
  side : Side
  id : ObjectId
  deriving DecidableEq

theorem separated (i j : ObjectId) : Ref.mk .home i ≠ Ref.mk .guest j :=
  fun e => nomatch e

abbrev Slots := List (Ref × Cursor)

def lookup (x : Ref) : Slots → Option Cursor
  | [] => none
  | (r,c) :: rest => if x = r then some c else lookup x rest

def update (x : Ref) (c : Cursor) : Slots → Slots
  | [] => []
  | (r,s) :: rest =>
    if x = r then (r,c) :: rest else (r,s) :: update x c rest

def borrow (x : Ref) (slots : Slots) : Objects.Completion Reply × Slots :=
  match lookup x slots with
  | none => (.typeError,slots)
  | some c =>
    let r := resume c
    (.normal r,update x r.after slots)

theorem absent (missing : lookup x slots = none) : borrow x slots = (.typeError,slots) := by
  rw [borrow,missing]

theorem changed (hit : lookup x slots = some c) (next : Cursor) :
    lookup x (update x next slots) = some next := by
  induction slots with
  | nil => cases hit
  | cons p ps ih =>
    obtain ⟨r,s⟩ := p
    by_cases e : x = r
    · rw [update,ite_eq_left e,lookup,ite_eq_left e]
    · rw [lookup,ite_eq_right e] at hit
      rw [update,ite_eq_right e,lookup,ite_eq_right e]
      exact ih hit

theorem frame (other : y ≠ x) (next : Cursor) (slots : Slots) :
    lookup y (update x next slots) = lookup y slots := by
  induction slots with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨r,s⟩ := p
    by_cases e : x = r
    · subst r
      rw [update,ite_eq_left rfl,lookup,ite_eq_right other,lookup,ite_eq_right other]
    · rw [update,ite_eq_right e,lookup,lookup,ih]

theorem resumed (hit : lookup x slots = some c) :
    ∃ r next, borrow x slots = (.normal r,next) ∧ Advances c r ∧
      lookup x next = some r.after ∧ ∀ y, y ≠ x → lookup y next = lookup y slots := by
  rw [borrow,hit]
  exact ⟨_,_,rfl,advances _,changed hit _,fun y ne => frame ne _ _⟩

end JsProof.Test262.StringIteratorForeign

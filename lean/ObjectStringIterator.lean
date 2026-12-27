import ObjectStringUnicode

/-! ECMA-262 (2025) §§22.1.3.36 and 22.1.5.1.1. Represent a suspended
string generator by the exact unconsumed suffix. An adjacent surrogate
pair yields once. An unpaired surrogate is returned unchanged. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Strings.Iteration
open Values (Text)
open Values.Text (SurrogatePair)

inductive Cursor where
  | ready (suffix : Text)
  | completed
  deriving Repr, Lean.ToExpr, DecidableEq

structure Reply where
  value : Option Text
  after : Cursor
  deriving Repr, Lean.ToExpr, DecidableEq

def Cursor.remaining : Cursor → Text
  | .ready s => s
  | .completed => []

def done : Reply := ⟨none,.completed⟩
def resume : Cursor → Reply
  | .completed | .ready [] => done
  | .ready [u] => ⟨some [u],.ready []⟩
  | .ready (u :: v :: xs) =>
    if SurrogatePair u v then ⟨some [u,v],.ready xs⟩
    else ⟨some [u],.ready (v :: xs)⟩

inductive Advances : Cursor → Reply → Prop where
  | completed : Advances .completed done
  | empty : Advances (.ready []) done
  | single : (∀ v ys, xs = v :: ys → ¬SurrogatePair u v) →
      Advances (.ready (u :: xs)) ⟨some [u],.ready xs⟩
  | pair : SurrogatePair u v →
      Advances (.ready (u :: v :: xs)) ⟨some [u,v],.ready xs⟩

theorem advances (c : Cursor) : Advances c (resume c) := by
  cases c with
  | completed => exact .completed
  | ready s =>
    cases s with
    | nil => exact .empty
    | cons u xs =>
      cases xs with
      | nil => exact .single (by intro _ _ no;cases no)
      | cons v ys =>
        rw [resume]
        split
        next yes => exact .pair yes
        next no => exact .single (by intro _ _ eq;cases eq;exact no)

theorem resume_iff : resume c = r ↔ Advances c r := by
  constructor
  · rintro rfl;exact advances _
  · intro proof
    cases proof with
    | completed | empty => rfl
    | pair pair => rw [resume,ite_eq_left pair]
    | @single xs u no =>
      cases xs with
      | nil => rfl
      | cons v ys => rw [resume,ite_eq_right (no v ys rfl)]

theorem Advances.unique (left : Advances c r) (right : Advances c q) : r = q :=
  (resume_iff.mpr left).symm.trans (resume_iff.mpr right)

theorem Advances.suffix (step : Advances c r) :
    r.value.getD [] ++ r.after.remaining = c.remaining := by
  cases step <;> rfl

theorem Advances.shorter (step : Advances c r) (more : r.value = some s) :
    r.after.remaining.length < c.remaining.length := by
  cases step with
  | completed | empty => cases more
  | single => exact Nat.lt_succ_self _
  | pair => exact Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _)

theorem Advances.stable (step : Advances c r) (endOfInput : r.value = none) :
    r = done ∧ resume r.after = done := by
  cases step <;> cases endOfInput <;> exact ⟨rfl,rfl⟩

def split : Text → List Text
  | [] => []
  | [u] => [[u]]
  | u :: v :: tail =>
    if SurrogatePair u v then [u,v] :: split tail else [u] :: split (v :: tail)

inductive Drains : Cursor → List Text → Prop where
  | empty : Advances c done → Drains c []
  | step : Advances c ⟨some head,after⟩ → Drains after rest → Drains c (head :: rest)

theorem drains (s : Text) : Drains (.ready s) (split s) := by
  induction s using split.induct with
  | case1 => exact .empty .empty
  | case2 u => exact .step (.single (by intro _ _ no;cases no)) (.empty .empty)
  | case3 _ _ _ pair ih =>
    rw [split,ite_eq_left pair]
    exact .step (.pair pair) ih
  | case4 _ _ _ no ih =>
    rw [split,ite_eq_right no]
    exact .step (.single (by intro _ _ eq;cases eq;exact no)) ih

theorem Drains.exactText (run : Drains c chunks) : chunks.flatten = c.remaining := by
  induction run with
  | empty step => exact step.suffix
  | step next _ ih =>
    rw [List.flatten_cons,ih]
    exact next.suffix

theorem roundtrip (s : Text) : (split s).flatten = s := (drains s).exactText

end JsProof.Objects.Strings.Iteration

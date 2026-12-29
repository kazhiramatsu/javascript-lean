import ObjectIteratorMoves

/-!
IteratorCloseAll, ECMA-262 draft §7.4.12. The list is in acquisition order.
There is a close per live record, even if two records refer to the same
object. An abrupt completion stays pending through every earlier record.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Iteration.Zip
open Values
open Assignment.Closing (Hooks Closed close close_iff)
open Keyed.Constructor (Reason)

variable {S : Type}

variable {A : Type}

def closeAll (ops : Hooks S) : List Record → Heap S → Completion A → Option (Outcome S A)
  | [],h,pending => some (pending,h)
  | r::rs,h,pending => do
    let (next,s) ← closeAll ops rs h pending
    close ops s r.iterator next

inductive Unwound (ops : Hooks S) (h : Heap S) (pending : Completion A) :
    List Record → Outcome S A → Prop where
  | nil : Unwound ops h pending [] (pending,h)
  | cons {r : Record} (later : Unwound ops h pending rs (next,s))
      (one : Closed ops s r.iterator next out) : Unwound ops h pending (r::rs) out

variable {ops : Hooks S} {h : Heap S} {pending : Completion A} {rs : List Record}
  {out other : Outcome S A}

theorem Unwound.run (u : Unwound ops h pending rs out) :
    closeAll ops rs h pending = some out := by
  induction u with
  | nil => rfl
  | cons _ one ih => rw [closeAll,ih]; exact close_iff.mpr one

theorem closeAll_iff : closeAll ops rs h pending = some out ↔ Unwound ops h pending rs out := by
  refine ⟨?_,Unwound.run⟩
  induction rs generalizing out with
  | nil => intro ok; cases ok; exact .nil
  | cons r rs ih =>
    rw [closeAll]
    cases run : closeAll ops rs h pending with
    | none => intro bad; cases bad
    | some pair =>
      obtain ⟨e,t⟩ := pair
      intro ok
      exact .cons (ih run) (close_iff.mp ok)

theorem Unwound.unique (a : Unwound ops h pending rs out)
    (b : Unwound ops h pending rs other) : out = other :=
  Option.some.inj (a.run.symm.trans b.run)

/-- Split the reverse execution at any acquisition boundary. The first
group acquired receives the exact heap and pending completion of the last. -/
theorem unwind_append {left right : List Record} :
    Unwound ops h pending (left ++ right) out ↔
      ∃ mid s, Unwound ops h pending right (mid,s) ∧ Unwound ops s mid left out := by
  induction left generalizing out with
  | nil =>
    rw [List.nil_append]
    constructor
    · cases out
      exact fun u => ⟨_,_,u,.nil⟩
    · rintro ⟨_,_,u,v⟩
      cases v
      exact u
  | cons r left ih =>
    rw [List.cons_append]
    constructor
    · intro u
      cases u with
      | cons later one =>
        obtain ⟨mid,s,y,z⟩ := ih.mp later
        exact ⟨mid,s,y,.cons z one⟩
    · rintro ⟨mid,s,y,z⟩
      cases z with
      | cons later one => exact .cons (ih.mpr ⟨mid,s,y,later⟩) one

def abrupt (err : Reason) : Completion A :=
  match err with
  | .typeError => .typeError
  | .thrown e => .throwValue e

theorem Unwound.saved {err : Reason} (u : Unwound ops h (abrupt err) rs out) :
    out.1 = abrupt err := by
  induction u with
  | nil => rfl
  | cons _ one ih =>
    change _ = abrupt err at ih
    dsimp only at ih
    rw [ih] at one
    obtain ⟨result,_,rfl⟩ := one
    cases err <;> rfl

theorem first_failure {right left : List Record} {s : Heap S} {err : Reason}
    (seen : Unwound ops h pending right (abrupt err,s))
    (all : Unwound ops h pending (left ++ right) out) :
    out.1 = abrupt err ∧ Unwound ops s (abrupt err) left out := by
  obtain ⟨_,_,got,tail⟩ := unwind_append.mp all
  cases seen.unique got
  exact ⟨tail.saved,tail⟩

end JsProof.Objects.Iteration.Zip

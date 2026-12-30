import ObjectIntlDateConflictAccess
import ObjectIntlDateOffsetReject

/-!
After all fields have been checked and formatMatcher defaults to best fit, a supplied style conflicts with an explicit component. Derive the two flags from option reads before producing TypeError.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DateConflict
open Values (Text)
open Options (ascii)
open Digits.Access (literal peek)

def valid (x : Row) :=
  allowed x.key.rule x.value && allowed Constraint.Column.dateStyle.rule (.string x.choice)

def hasComponent (o : Object) := ∃ k ∈ Options.components, peek o k ≠ .undef
def hasStyle (o : Object) := peek o "dateStyle" ≠ .undef ∨ peek o "timeStyle" ≠ .undef

theorem listed (k : Field) : k.name ∈ Options.components := by
  cases k <;> repeat first | exact .head _ | apply List.Mem.tail

theorem matcher (k : Field) (s : Style) :
    Options.field "formatMatcher" ≠ Options.field k.name ∧
    Options.field "formatMatcher" ≠ Options.field s.name := by
  constructor
  · cases k <;> exact of_decide_eq_true rfl
  · cases s <;> exact of_decide_eq_true rfl

structure Ready (x : Row) (o : Object) : Prop where
  component : Converted x.key.rule (peek o x.key.name)
  formatMatcher : peek o "formatMatcher" = .undef
  style : Converted Constraint.Column.dateStyle.rule (peek o x.style.name)
  explicit : hasComponent o
  styled : hasStyle o

theorem ready {x : Row} (ok : valid x = true) (computed : Bool) :
    Ready x (literal (x.bag computed)) := by
  rw [valid,Bool.and_eq_true] at ok
  have got := contents x computed
  refine ⟨?_,got.absent _ (matcher x.key x.style).1 (matcher x.key x.style).2,?_,⟨_,listed x.key,?_⟩,?_⟩
  · rw [got.first]; exact converted ok.1
  · rw [got.second]; exact converted ok.2
  · rw [got.first]
    cases x.value <;> intro nope <;> cases nope
  · have seen := got.second
    cases h : x.style with
    | date =>
      rw [h] at seen
      left
      rw [←show Style.date.name = "dateStyle" from rfl,seen]
      exact fun bad => nomatch bad
    | time =>
      rw [h] at seen
      right
      rw [←show Style.time.name = "timeStyle" from rfl,seen]
      exact fun bad => nomatch bad

inductive Reject (o : Object) : NumericAbrupt.Error → Prop where
  | clash : hasStyle o → hasComponent o → Reject o .type

structure Refused (computed : Bool) (x : Row) (h : Heap Unit) : Prop where
  localized : Canonical.collectInput Canonical.Box.ops Filter.before (DateOffset.locale computed) =
    some (.normal (DateOffset.tags computed),DateOffset.after computed)
  keys : ContentsOf x computed
  gets : Read x computed
  permitted : Ready x (literal (x.bag computed))
  stop : Reject (literal (x.bag computed)) .type
  error : NumericAbrupt.Caught h .type

theorem refused {x : Row} (ok : valid x = true) (computed : Bool)
    {h} (init : NumericAbrupt.Ready h) : Refused computed x h := by
  have pass := ready ok computed
  exact ⟨DateOffset.collected _,contents _ _,read _ _,pass,.clash pass.styled pass.explicit,
    NumericAbrupt.caught init _⟩

inductive Attempts (computed : Bool) : List Row → Heap Unit → Prop where
  | done : NumericAbrupt.Ready h → Attempts computed [] h
  | next : Refused computed x h →
      Attempts computed xs (NumericAbrupt.extend h .type) → Attempts computed (x::xs) h

theorem all {xs} (ok : List.all xs valid = true) (computed : Bool)
    {h} (init : NumericAbrupt.Ready h) : Attempts computed xs h := by
  induction xs generalizing h with
  | nil => exact .done init
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    have step := refused ok.1 computed init
    exact .next step (ih ok.2 step.error.keep)

end JsProof.Objects.Intl.DateConflict

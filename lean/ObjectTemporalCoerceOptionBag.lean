import ObjectTemporalCoerceOptionTrace
import ObjectTemporalOptionOrder

/-!
The options literal has one variable field and may set smallestUnit
before roundingMode. The projection contains the literal at index 8.
Get for an absent key searches Object.prototype. Null, false and the
empty string are present values.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.CoerceOption
open Options (Field ascii)
open Values (Number Text)

structure Bag where
  field : Field
  unit : Option Text := none
  deriving Repr, Lean.ToExpr

def key (k : Field) : Key := .string (ascii k.name)

def Bag.valid (b : Bag) := b.unit.isNone || decide (b.field = .roundingMode)

def Bag.fixed (b : Bag) (k : Field) :=
  if k = .smallestUnit then b.unit else none

def Bag.lookup (b : Bag) (x : Text) (k : Field) :=
  if k = b.field then some x else b.fixed k

def literal (b : Bag) (sample : Sample) : Object :=
  let o : Object := {prototype := some 0}
  let base := match b.unit with
    | some u => o.put (key .smallestUnit) (.data (.primitive (.text u)) true true true)
    | none => o
  base.put (key b.field) (.data sample.value true true true)

def readValue (b : Bag) (sample : Sample) (k : Field) : Value :=
  if k = b.field then sample.value
  else match b.fixed k with
    | none => .undef
    | some x => .primitive (.text x)

private def decode (v : Key) : Option Field :=
  let all : List Field := [.largestUnit,.smallestUnit,.unit,.relativeTo,
    .roundingIncrement,.roundingMode,.calendarName,.fractionalSecondDigits,
    .offset,.timeZone,.timeZoneName,.overflow,.disambiguation]
  all.find? (fun k => decide (v = key k))

theorem distinct {a b : Field} (ne : a ≠ b) : key a ≠ key b := by
  have inv (f : Field) : decode (key f) = some f := by cases f <;> rfl
  intro eq
  have same := congrArg decode eq
  rw [inv,inv] at same
  exact ne (Option.some.inj same)

def Seen (b : Bag) (sample : Sample) (x : Text) (log : List Event) (k : Field) :=
  let h := realm (literal b sample) x log
  Get access h 8 (key k) (.object 8) 2 (.normal (readValue b sample k),h)

theorem parent (b : Bag) (sample : Sample) : (literal b sample).prototype = some 0 := by
  unfold literal
  cases b.unit <;> rfl

theorem seen (b : Bag) (sample : Sample) (x : Text) (log : List Event) (k : Field) :
    Seen b sample x log k := by
  unfold Seen
  by_cases main : k = b.field
  · subst k
    rw [readValue,ite_eq_left rfl]
    exact ⟨_,Search.own rfl (Object.own_put _ _ _),Objects.Read.data⟩
  rw [readValue,ite_eq_right main]
  have absent : root.own (key k) = none := by cases k <;> rfl
  have ne := distinct main
  have next := parent b sample
  cases fixed : b.fixed k with
  | none =>
    have miss : (literal b sample).own (key k) = none := by
      rw [literal,Object.own_put_other _ ne]
      by_cases lower : k = .smallestUnit
      · rw [Bag.fixed,ite_eq_left lower] at fixed
        rw [fixed]; rfl
      cases b.unit with
      | none => rfl
      | some u =>
        rw [Object.own_put_other _ (distinct lower)]
        rfl
    exact ⟨_,Search.parent rfl miss next (.missing rfl absent rfl),Objects.Read.absent⟩
  | some u =>
    unfold Bag.fixed at fixed
    split at fixed
    · next lower =>
      subst k
      have own : (literal b sample).own (key .smallestUnit) =
          some (.data (.primitive (.text u)) true true true) := by
        rw [literal,Object.own_put_other _ ne,fixed]
        exact Object.own_put _ _ _
      exact ⟨_,Search.own rfl own,Objects.Read.data⟩
    · cases fixed

end JsProof.Objects.Temporal.CoerceOption

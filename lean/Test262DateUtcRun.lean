import Test262DateStaticsRealm
import Test262DateFieldsCalendar

/-!
The lookup selects the Date constructor's UTC method. No local offset
or clock is involved. SameValue observes NaN and both signs of zero.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DateUtc
open DateFields (Numbered number numbered result Evaluated evaluate evaluated)
open DateStatics (Loads)
open Objects.Dates

theorem method : Loads 5 "UTC" (.object 9) := by
  intro call
  exact ⟨some ⟨_,.data _ _ _ _⟩,Objects.search_iff.mpr rfl,.data⟩

structure Row where
  arguments : List DateFields.Term
  expected : DateFields.Term
  same : Bool
  deriving Repr, Lean.ToExpr

abbrev Program := List Row

def wants : DateFields.Term → Bool
  | .undef => false
  | _ => true

def compares (row : Row) (e : Epoch) : Bool :=
  wants row.expected && (number row.expected).any fun n =>
    decide ((result e).sameValue n = row.same)

def Row.ok (row : Row) := (evaluate row.arguments).any (compares row)

def check (p : Program) := decide (p.isEmpty = false) && p.all Row.ok

def Compared (row : Row) (e : Epoch) :=
  wants row.expected = true ∧ ∃ x, Numbered row.expected x ∧ (result e).sameValue x = row.same

theorem compared {row e} (ok : compares row e = true) : Compared row e := by
  obtain ⟨admitted,test⟩ := Bool.and_eq_true_iff.mp ok
  cases got : number row.expected with
  | none => rw [got] at test;cases test
  | some x =>
    rw [got] at test
    exact ⟨admitted,x,numbered got,of_decide_eq_true test⟩

def Checked (row : Row) := ∃ e, Evaluated row.arguments e ∧ Compared row e

theorem checked {row} (ok : Row.ok row = true) : Checked row := by
  unfold Row.ok at ok
  cases seen : evaluate row.arguments with
  | none => rw [seen] at ok; cases ok
  | some e =>
    rw [seen] at ok
    exact ⟨e,evaluated seen,compared ok⟩

def Verified (p : Program) :=
  DateStatics.Ready ∧ Loads 5 "UTC" (.object 9) ∧ p.isEmpty = false ∧ ∀ row ∈ p, Checked row

theorem allRows {p : Program} (ok : p.all Row.ok = true) : ∀ row ∈ p, Checked row := by
  induction p with
  | nil => intro _ no;cases no
  | cons row rs ih =>
    rw [List.all_cons] at ok
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    intro r hit
    cases hit with
    | head => exact checked head
    | tail _ member => exact ih tail r member

theorem verified {p} (ok : check p = true) : Verified p := by
  obtain ⟨start,all⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨DateStatics.ready,method,of_decide_eq_true start,allRows all⟩

end JsProof.Test262.DateUtc

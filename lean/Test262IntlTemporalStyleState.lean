import Test262IntlTemporalStyleRead
import ObjectIntlTemporalStyleSchedule

/-!
Table lookups select the values parsed from the actual Script.
A missing key cannot pass on a default. The recursive execution
retains prior results for the nested equality, and resumes after
the TypeError expected by assert.throws.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTemporalStyle
open Values (Text Number)
open Objects


open Intl.TemporalStyle
open Intl.DatePlain (Shape)
open Intl.Options (ascii)

open Intl.TemporalStyle (value)

def offset : Style → Nat
  | .full => 0
  | .long => 1
  | .medium => 2
  | .short => 3

structure Supplied (p : Program) : Prop where
  dates : p.dates = table p.shape
  times : p.times = flags p.shape
  selectedDate : p.shape ≠ .time → ∀ d,
    ArrayJoin.item p.dates (offset d) = some (dateHints p.shape d)
  selectedTime : p.shape = .time ∨ p.shape = .dateTime → ∀ t,
    ArrayJoin.item p.times (offset t) = some (timeFlags t)

theorem supplied {p} (ok : verify p = true) : Supplied p := by
  rw [verify,decide_eq_true_eq] at ok
  refine ⟨ok.1,ok.2,?_,?_⟩
  · intro valid d
    rw [ok.1,table,ite_eq_right valid]
    cases d <;> rfl
  · intro valid t
    rw [ok.2,flags,ite_eq_left valid]
    cases t <;> rfl

def Earlier (past : List Request) : Test → Prop
  | .same r => r ∈ past
  | _ => True

theorem earlier {past test} (seen : prior past test = true) :
    Earlier past test := by
  cases test with
  | same r => exact remember seen
  | _ => trivial

structure Invocation (s : Shape) (r : Request) (past : List Request) : Prop where
  getters : Intl.DateAccess.Visited r.entries
  boundMethod : ∀ proto fn st, Intl.DateAccess.Received proto fn st
  reference : Earlier past (observe s r)
  overlap : (project s r).map Plan.fields = target s r
  abrupt : run s r = .typeError ↔ applicable s r = false
  returns : Correct (run s) r (observe s r)

inductive Executed (s : Shape) : List Request → List Request → Prop
  | done : Executed s past []
  | step : Invocation s r past → Executed s (r::past) todo → Executed s past (r::todo)

theorem execute {s past todo} (ok : ordered s past todo = true) : Executed s past todo := by
  induction todo generalizing past with
  | nil => exact .done
  | cons r todo ih =>
    rw [ordered,Bool.and_eq_true] at ok
    exact .step ⟨Intl.DateAccess.visited _,Intl.DateAccess.received,earlier ok.1,selected ..,
      blocked ..,correct ..⟩ (ih ok.2)

end JsProof.Test262.IntlTemporalStyle

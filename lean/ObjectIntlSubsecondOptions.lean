import ObjectIntlDateAccess
import ObjectIntlDateConflictAccess
import Test262Reflexivity

/-!
CreateDateTimeFormat reads minute and second before fractional
second precision. A missing own key and an explicit undefined have
different literal shapes but the same default. A precision outside
1..3 produces a RangeError before timeZoneName is read.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Subsecond
open DateConflict (Field Converted converted Input)
open Digits.Access (Entries Walk literal peek)
open Values (Text Number)
open Options (ascii)

inductive Setting where
  | omitted | undef | one | two | three
  deriving DecidableEq, Repr, Lean.ToExpr

def Setting.digits : Setting → Option Nat
  | .omitted | .undef => none
  | .one => some 1
  | .two => some 2
  | .three => some 3

def numeric := Input.string (ascii "numeric")
def base : Entries := [("minute",numeric.value),("second",numeric.value)]
def extra (v : Value) := base ++ [("fractionalSecondDigits",v)]
def Setting.value (s : Setting) :=
  match s.digits with
  | none => Value.undef
  | some n => (Input.number n).value

def bag : Setting → Entries
  | .omitted => base
  | s => extra s.value

def checked (o : Object) : Prop := ∀ k ∈ [Field.minute,.second],
  peek o k.name = numeric.value ∧ Converted k.rule numeric.value

theorem readBoth {o} (m : peek o "minute" = numeric.value) (s : peek o "second" = numeric.value) :
    checked o := by
  intro k mem
  rcases List.mem_cons.mp mem with a|b
  · subst k
    exact ⟨m,converted (x:=numeric) (by kernel_rfl)⟩
  rcases List.mem_cons.mp b with a|b
  · subst k
    exact ⟨s,converted (x:=numeric) (by kernel_rfl)⟩
  · cases b

structure Initialized (s : Setting) : Prop where
  reads : DateAccess.Visited (bag s)
  other : checked (literal (bag s))
  digits : peek (literal (bag s)) Field.digits.name = s.value
  valid : ∀ n, s.digits = some n → Converted Field.digits.rule (Input.number n).value

theorem initialized (s : Setting) : Initialized s := by
  refine ⟨DateAccess.visited _,readBoth (by cases s <;> rfl) (by cases s <;> rfl),
    by cases s <;> rfl,?_⟩
  intro n h
  cases s <;> cases h <;> exact converted (x:=.number _) (by kernel_rfl)

def untilDigits := Options.resolve .dateTime ++ ["timeZone","weekday","era","year","month",
  "day","dayPeriod","hour","minute","second","fractionalSecondDigits"]

theorem order : Options.names .dateTime =
    untilDigits ++ ["timeZoneName","formatMatcher","dateStyle","timeStyle"] := rfl

def readCount (v : Number) : Except Unit Nat :=
  if Constraint.within 1 3 v then .ok (Digits.rounded v) else .error ()

structure Rejected (n : Nat) : Prop where
  ordered : ∀ {h : Heap Unit} (call : Calls Unit) {i}, h.node 0 = some {} →
    h.node i = some (literal (extra (Input.number n).value)) →
    Walk call h i (literal (extra (Input.number n).value)) untilDigits
  before : checked (literal (extra (Input.number n).value))
  coerced : Digits.Access.ToNumber (peek (literal (extra (Input.number n).value))
    Field.digits.name) (some (.ofNat n))
  invalid : ¬ Constraint.Bounded 1 3 (.ofNat n)
  rangeError : readCount (.ofNat n) = .error ()

theorem rejected {n : Nat} (no : Constraint.within 1 3 (.ofNat n) = false) : Rejected n := by
  refine ⟨fun {_} call {_} root node => Digits.Access.walk call root node
    (Digits.Access.plain _) _,readBoth rfl rfl,Digits.Access.number rfl,?_,?_⟩
  · intro valid
    exact Bool.false_ne_true (no.symm.trans (Constraint.within_iff.mpr valid))
  · rw [readCount,no];rfl

theorem invalid : Rejected 0 ∧ Rejected 4 :=
  ⟨rejected (by kernel_rfl),rejected (by kernel_rfl)⟩

end JsProof.Objects.Intl.Subsecond

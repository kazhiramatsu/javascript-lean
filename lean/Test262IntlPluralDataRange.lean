import Test262IntlPluralDataRead
import Test262IntlPluralExactCheck

/-!
US English cardinal ranges on small nonnegative integers. ECMA-402 17.5.4 runs the cardinal rules directly when formatting both numbers gives the same string. Otherwise the sole data hypothesis used here is other × other → other.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPluralData
open Values Objects


open Intl.PluralData
open Intl.MathRange (Category Amount Pair)
open Intl.PluralExact
open IntlRangeErrors (Setup)
open Intl.Options (ascii)

structure English where
  format : Nat → Text
  combine : Category → Category → Category
  relation : combine .other .other = .other

def english (n : Nat) := cardinal .en { whole := n }

def English.classify (e : English) (a b : Nat) :=
  if e.format a = e.format b then english a else e.combine (english a) (english b)

/-- Only the natural-number branch is reachable from the source here. -/
def English.rules (e : English) : Rules where
  cardinal x := english x.natAbs
  range
    | ⟨.integer (.ofNat a),.integer (.ofNat b)⟩ => e.classify a b
    | _ => .other
  negativeZero := english 0

theorem equal (e : English) (n : Nat) : e.classify n n = english n := by
  rw [English.classify,ite_eq_left rfl]

theorem others (e : English) {a b} (left : english a = .other) (right : english b = .other) :
    e.classify a b = .other := by
  rw [English.classify,left,right,e.relation]
  split <;> rfl

def Interval.verify (p : Interval) :=
  IntlPluralExact.numeralOK p.start && IntlPluralExact.numeralOK p.stop &&
    decide (english p.start = .other) && decide (english p.stop = .other) &&
    decide (ascii Category.other.name = p.expected)

def Observed (p : Interval) :=
  ∀ (e : English) (ops : Strings.Ops Unit), ops.codec = IntlLocaleRange.codec →
    ∀ h proto, ∃ c : Category, double e.rules Setup.us.slots ops h (.object Setup.us.receiver)
      (num p.start) (num p.stop) proto = some (.normal c,h) ∧ ascii c.name = p.expected

theorem observed {p} (ok : Interval.verify p = true) : Observed p := by
  rw [Interval.verify,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq] at ok
  intro e ops codec h proto
  have exactA := IntlPluralExact.convert ok.1.1.1.1 codec h
  have exactB := IntlPluralExact.convert ok.1.1.1.2 codec h
  refine ⟨e.classify p.start p.stop,sameRange Setup.us.prepared.brand exactA exactB
    e.rules proto false false,?_⟩
  rw [others e ok.1.1.2 ok.1.2]
  exact ok.2

end JsProof.Test262.IntlPluralData

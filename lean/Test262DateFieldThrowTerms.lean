import ObjectDateParameter
import Test262DateUtcRun

/-! Primitive prefixes preserve the binary64 argument identities.
An invalid epoch here records completion of ToNumber on a non-finite
value. It cannot abort conversion of the remaining supplied fields. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 1700000
namespace JsProof.Test262.DateFieldThrow
open Objects Dates
open Dates.Parameter (Site)
open GeneratorMeta (key V)

inductive Term where
  | nat (n : Nat) | nan | infinity
  deriving Lean.ToExpr

def Term.value : Term → V
  | .nat n => (Epoch.finite (n : Int)).value
  | .nan => .primitive (.number .nan)
  | .infinity => .primitive (.number .posInfinity)

def Term.epoch : Term → Epoch
  | .nat n => .finite n
  | _ => .invalid

def Term.small (t : Term) := t.epoch.safe

theorem direct (ops : Conversion.Operations S) (sym : SymbolId) (w : World S)
    {t : Term} (h : t.small = true) :
    Parameter.coerce ops sym t.value w = some (.normal t.epoch,w) := by
  cases t with
  | nan | infinity => rfl
  | nat n => exact numeric_exact (x:=.finite n) h w

theorem before (ops : Conversion.Operations S) (sym : SymbolId) (w : World S)
    {ts : List Term} (h : ts.all Term.small = true) :
    Converts (Parameter.coerce ops sym) (ts.map Term.value) w
      (.normal (ts.map Term.epoch)) w := by
  induction ts with
  | nil => exact .done
  | cons t ts ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    exact .more (direct ops sym w h.1) (ih h.2)

structure Program where
  site : Site
  textThrow : Nat
  numericThrow : Nat
  expected : Nat
  groups : List (List Term)
  deriving Lean.ToExpr

def scalar (n : Nat) := (Epoch.finite (n : Int)).value
def small (n : Nat) := decide (n ≤ 9007199254740991)

theorem scalar_exact (h : small n = true) :
    (Values.Number.ofInt n).finiteUnits = some (false,n * 2^1074) := by
  have bound : (n : Int).natAbs ≤ 2^53 :=
    Nat.le_trans (show n ≤ 9007199254740991 from of_decide_eq_true h) (by decide)
  rw [Values.Number.int_exact bound,decide_eq_false (Int.not_lt_of_ge (Int.natCast_nonneg n))]
  rfl

end JsProof.Test262.DateFieldThrow

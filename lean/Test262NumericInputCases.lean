import Test262NumericInputNaNs
import Test262Lex
import Test262Source

/-!
Numeric probes share one ToNumber inverse. The implementation-approximated Math.pow(2,53) branch is explicit. Each call may have an independent finite choice. A NaN candidate refutes both targets if the condition is dropped.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumericInput
open JsProof.Values JsProof.Objects
open JsProof.Test262.NumericGlobals (Predicate Invoked V)
open JsProof.Objects.Conversion (valueOfKey toStringKey)

inductive Argument where
  | omitted
  | primitive (d : Datum)
  | array (lane : Lane)
  | power (negative : Bool)
  deriving Repr, DecidableEq, Lean.ToExpr

def Argument.conditional : Argument → Bool
  | .power .. => true
  | _ => false

def signed (neg : Bool) (x : Number) := if neg then x.negate else x

def Argument.input (choice : Number) : Argument → List V
  | .omitted => []
  | .primitive d => [.primitive d]
  | .array _ => [.object 5]
  | .power neg => [.primitive (.number (signed neg choice))]

def Argument.store : Argument → Store
  | .array x => singleton x
  | _ => empty

structure Probe where
  arg : Argument
  expected : Bool
  deriving Repr, DecidableEq, Lean.ToExpr

def accepts (p : Predicate) (q : Probe) (choice : Number) :=
  match NumericGlobals.run ops p q.arg.store (q.arg.input choice) with
  | some (.normal b,_) => decide (b = q.expected)
  | _ => false

def Tested (p : Predicate) (q : Probe) (choice : Number) :=
  Invoked ops p q.arg.store (q.arg.input choice) (.normal q.expected,q.arg.store)

theorem primitive_clean {v : Datum}
    (ok : NumericGlobals.run ops p empty [.primitive v] = some (.normal b,t)) : t = empty := by
  obtain ⟨_,step,_⟩ := NumericGlobals.boolean.mp ok
  cases step with
  | value conversion _ => cases conversion; rfl

theorem accepts_iff : accepts p q choice = true ↔ Tested p q choice := by
  unfold Tested
  rw [← NumericGlobals.invoked_iff]
  constructor
  · intro ok
    rw [accepts] at ok
    split at ok
    next b t call =>
      have same : b = q.expected := of_decide_eq_true ok
      obtain ⟨a,want⟩ := q
      have state : t = a.store := by
        cases a with
        | omitted => cases call;rfl
        | primitive v => exact primitive_clean call
        | array x =>
          have hit := NumericGlobals.invoked_iff.mpr (from_array x p)
          change NumericGlobals.run ops p (singleton x) [.object 5] = _ at call
          rw [hit] at call;cases call;rfl
        | power neg => cases call;rfl
      exact call.trans (congrArg some (Prod.ext (congrArg Objects.Completion.normal same) state))
    · contradiction
  · intro call
    rw [accepts,call]
    exact decide_eq_true rfl

def reference := Number.ofNat (2^53)

theorem approximation : NumberExponent.Approximation (.ofNat 2) (.ofNat 53) :=
  (NumberExponent.unsupported _ _).mp (by kernel_rfl)

theorem reference_finite : reference.isFinite = true := by kernel_rfl

theorem signed_reference (finite : x.isFinite = true) (neg : Bool) (p : Predicate) :
    p.inspect (signed neg x) = p.inspect (signed neg reference) := by
  have sign (v : Number) : p.inspect (signed neg v) = p.inspect v := by
    cases v <;> cases p <;> cases neg <;> rfl
  rw [sign,sign]
  cases p with
  | finite => exact finite.trans reference_finite.symm
  | nan =>
    have false_nan (v : Number) (ok : v.isFinite = true) :
        Predicate.nan.inspect v = false := by
      cases v with
      | nan => cases ok
      | signed => rfl
    rw [false_nan x finite,false_nan reference reference_finite]

theorem universal (ok : accepts p q reference = true) (choice : Number)
    (valid : q.arg.conditional = true → choice.isFinite = true) : Tested p q choice := by
  apply accepts_iff.mp
  obtain ⟨arg,want⟩ := q
  cases arg with
  | power neg =>
    change decide (p.inspect (signed neg reference) = want) = true at ok
    change decide (p.inspect (signed neg choice) = want) = true
    rw [signed_reference (valid rfl)]
    exact ok
  | _ => exact ok

theorem nan_counter (p : Predicate) (neg : Bool) :
    accepts p ⟨.power neg,p.inspect reference⟩ .nan = false := by
  cases p <;> cases neg <;> kernel_rfl

end JsProof.Test262.NumericInput

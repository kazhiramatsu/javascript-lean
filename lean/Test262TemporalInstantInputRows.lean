import Test262TemporalInstantInputExample
import Test262TemporalDayEdgeNumbers

/-!
A fresh Symbol may use any identity. No input retains that identity. A successful millisecond read is a floor even before 1970, with an exact binary64 result and a nonnegative nanosecond remainder.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalInstantInput
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key)
open TemporalBuiltin (ValueSlot Resolved resolved)
open IntrinsicOwn (HasSlot Reads)
open TemporalAccessor (Obtained)

inductive Argument where
  | scalar (d : Values.Datum)
  | exact (expr : TemporalDayEdge.Expr)
  | symbol
  deriving Lean.ToExpr

def Argument.value (id : SymbolId) : Argument → V
  | .scalar d => .primitive d
  | .exact x => .primitive (.big x.value)
  | .symbol => .symbol id

inductive Given (id : SymbolId) : Argument → V → Prop where
  | scalar (d) : Given id (.scalar d) (.primitive d)
  | exact : TemporalDayEdge.Evaluates e z → Given id (.exact e) (.primitive (.big z))
  | symbol : Given id .symbol (.symbol id)

theorem given (id : SymbolId) (a : Argument) : Given id a (a.value id) := by
  cases a with
  | scalar => exact .scalar _
  | exact => exact .exact (TemporalDayEdge.evaluated _)
  | symbol => exact .symbol

inductive Expect where
  | fails (why : Fault)
  | reads (binding : Option String) (instanceTest : Bool) (ms : Option Int) (ns : Int)
  deriving Lean.ToExpr

def Expect.expected : Expect → Outcome
  | .fails k => .abrupt k
  | .reads _ _ _ n => .created n

def Expect.binding : Expect → Option String
  | .fails _ => none
  | .reads name _ _ _ => name

def Expect.check : Expect → Bool
  | .reads _ _ (some m) n => decide (Now.millis n = m) && (Projection.Scalar.integer m).safe
  | _ => true

def Expect.Valid : Expect → Prop
  | .reads _ _ (some m) n =>
      Now.millis n = m ∧ (Projection.Scalar.integer m).Exact ∧
      n = 1000000*m + n % 1000000 ∧ 0 ≤ n % 1000000 ∧ n % 1000000 < 1000000
  | _ => True

theorem fields {x : Expect} (h : x.check = true) : x.Valid := by
  cases x with
  | fails => trivial
  | reads _ _ ms n =>
    cases ms with
    | none => trivial
    | some m =>
      simp only [Expect.check,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨same,ok⟩ := h
      cases same
      exact ⟨rfl,Projection.Scalar.exact ok,Projection.milliseconds n⟩

structure Row where
  entry : Entry
  arg : Argument
  expect : Expect
  deriving Lean.ToExpr

abbrev Program := List Row

def names : Program → List Key
  | [] => []
  | a::rs => match a.expect.binding with
    | none => names rs
    | some x => key x :: names rs

def Row.ok (a : Row) : Bool :=
  decide (run a.entry (a.arg.value 0) = some a.expect.expected) && a.expect.check

def check (p : Program) : Bool := decide (names p).Nodup && p.all Row.ok

structure Checked (a : Row) : Prop where
  input : ∀ id, Given id a.arg (a.arg.value id) ∧ Steps a.entry (a.arg.value id) a.expect.expected
  fields : a.expect.Valid

theorem independent (e : Entry) (a : Argument) (id : SymbolId) :
    run e (a.value id) = run e (a.value 0) := by cases a <;> cases e <;> rfl

theorem checked {a : Row} (h : a.ok = true) : Checked a := by
  simp only [Row.ok,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨fun id => ⟨given id _,steps ((independent _ _ id).trans h.1)⟩,fields h.2⟩

end JsProof.Test262.TemporalInstantInput

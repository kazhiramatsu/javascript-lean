import Test262IntlDurationPowerState
import Test262IntlDurationPowerNumber
import Test262IntlDurationPowerRead
import ObjectArrayLiteralIterator

/-!
Each dense literal is iterated in declaration order. For every outer key, negative tests precede positive tests, and every input is followed by its negation. Sizes are checked before constructing the traversal.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationPower
open Values Objects


open Intl.Duration (Axis Store)
open GeneratorMeta (V ascii)
open ArrayJoin.Dense (array)
open Iteration
open Objects.Compound.Power (Engine ExactAt)
open IntlDurationReject (Stable stable)

def label (k : Axis) : V := .primitive (.text (ascii k.name))
def operand (x : Expr) : V := .primitive (.number x.value)
def Program.table (p : Program) : Store :=
  let a := (service.created.allocate (array id (p.units.map label))).2
  let b := (a.allocate (array id (p.invalid.map operand))).2
  (b.allocate (array id (p.valid.map operand))).2

structure Request where
  axis : Axis
  expr : Expr
  expect : Bool

def Request.test (q : Request) :=
  decide (q.axis.below q.expr.step = q.expect)
def Request.arg (q : Request) : Case :=
  ⟨q.axis,q.expr.value,Int.ofNat q.expr.step,q.expect⟩

theorem right {q : Request} (ok : q.test = true) : Right q.arg :=
  ⟨q.expr.exact,of_decide_eq_true ok⟩

def Program.work (p : Program) := p.units.flatMap fun k =>
  (p.invalid.map fun x => Request.mk k x false) ++ (p.valid.map fun x => Request.mk k x true)

def bounded (xs : List α) := decide (0 < xs.length ∧ xs.length ≤ 8)

def verify (p : Program) :=
  (bounded p.units && bounded p.invalid && bounded p.valid) && p.work.all Request.test

theorem casesChecked {qs : List Request} (ok : qs.all Request.test = true) :
    ∀ c ∈ qs.map Request.arg, Right c := by
  induction qs with
  | nil => intro c mem; cases mem
  | cons q qs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    intro c mem
    cases mem with
    | head => exact right ok.1
    | tail _ later => exact ih ok.2 _ later

def Collected (h : Store) (a : Nat) (vs : List V) :=
  ∃ z, Indexed.Collected (Indexed.plain ⟨0,1⟩) (Indexed.start h a .value) vs z ∧
    z.heap.node a = some (array id vs) ∧ z.cursor.source = none

structure Nested (p : Program) (h : Store) : Prop where
  units : Collected h 12 (p.units.map label)
  invalid : Collected h 13 (p.invalid.map operand)
  valid : Collected h 14 (p.valid.map operand)

theorem fits {f : α → V} {xs : List α} (ok : bounded xs = true) :
    (xs.map f).length ≤ Arrays.maxLength := by
  rw [List.length_map]
  exact Nat.le_trans (of_decide_eq_true ok).2 (by decide)

theorem table {p : Program} (ok : verify p = true) {t : Store}
    (preserves : ∀ {i o}, p.table.node i = some o → t.node i = some o) : Nested p t := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  exact ⟨Indexed.Literal.dense _ (preserves rfl) (fits ok.1.1.1),
    Indexed.Literal.dense _ (preserves rfl) (fits ok.1.1.2),
    Indexed.Literal.dense _ (preserves rfl) (fits ok.1.2)⟩

structure TestedAll (p : Program) (e : Engine) : Prop where
  initialized : Intl.Created IntlUnboundMethods.ops (fun _ => IntlBrand.r.holder) .duration
    .omitted IntlBrand.r.ctor service.frame 11 service.created
  numbers : ∀ x, Expr.compute e x = some x.value
  table : Nested p p.table
  complete : ∃ t, Runs p.table (p.work.map Request.arg) t ∧ Stable service t ∧ Nested p t

theorem checked {p : Program} (ok : verify p = true) {e : Engine} (bound : ExactAt e 2 32) :
    TestedAll p e := by
  have start : Stable service p.table := (((stable _).allocate _).allocate _).allocate _
  obtain ⟨t,run,last⟩ := sequence start (casesChecked (Bool.and_eq_true_iff.mp ok).2)
  exact ⟨IntlUnboundMethods.installed service,Expr.evaluated bound,table ok (fun h => h),
    t,run,last,table ok (fun h => run.preserves h)⟩
end JsProof.Test262.IntlDurationPower

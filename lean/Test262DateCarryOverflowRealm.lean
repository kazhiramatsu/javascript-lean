import Test262DateCarryOverflowEffect

/-! Number.MAX_VALUE is an ordinary immutable data property in the
same realm as the Date constructor and its methods. No Number function
call is needed. The two operands are evaluated left to right. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2100000
namespace JsProof.Test262.DateCarryOverflow
open Objects Dates
open Values (Number)
open GeneratorMeta (key V)
open DateStatic.Example (table)
set_option exponentiation.threshold 4096

def base := DateStatic.Example.world ()
def numberId := base.heap.nodes.length
def maxValue := ClipWrite.arg Decimal.maxValue
def numericObject := ({prototype:=some table.realm.functionProto} : Object).put
  (key "MAX_VALUE") (.data maxValue false false false)
def initial := base.push numericObject none

structure Ready (w : World Unit) : Prop where
  date : DateStatic.Ready table 43 w
  max : IntrinsicOwn.HasSlot w.heap numberId (key "MAX_VALUE") (.data maxValue false false false)

theorem ready : Ready initial :=
  ⟨(DateStatic.Example.ready ()).preserved (base.pushed numericObject none).2.2.2,
    ⟨numericObject,(base.pushed numericObject none).2.1,Object.own_put _ _ _⟩⟩

theorem Ready.keep {w t} (h : Ready w) (ext : w.extendsHeap t) : Ready t :=
  ⟨h.date.preserved ext,DateRealm.keeps ext h.max⟩

inductive Atom where
  | maximum
  | literal (value : Number)
  deriving Lean.ToExpr

structure Term where
  negative : Bool
  operand : Atom
  deriving Lean.ToExpr

def Atom.value : Atom → Number
  | .maximum => Decimal.maxValue
  | .literal n => n

def Term.value (x : Term) := if x.negative then x.operand.value.negate else x.operand.value

inductive Loaded (w : World Unit) : Atom → Prop where
  | maximum : IntrinsicOwn.Reads w.heap numberId (key "MAX_VALUE") maxValue →
      Loaded w .maximum
  | literal : Loaded w (.literal n)

theorem loaded {w} (h : Ready w) (a : Atom) : Loaded w a := by
  cases a with
  | maximum => exact .maximum (IntrinsicOwn.HasSlot.read h.max)
  | literal => exact .literal

structure Pair where
  year : Term
  month : Term
  expected : Number
  deriving Lean.ToExpr

structure Inputs (w : World Unit) (p : Pair) : Prop where
  year : Loaded w p.year.operand
  month : Loaded w p.month.operand
  yearNumber : ∀ ops, Strings.toNumber ops w.heap (ClipWrite.arg p.year.value) =
    some (.normal p.year.value,w.heap)
  monthNumber : ∀ ops, Strings.toNumber ops w.heap (ClipWrite.arg p.month.value) =
    some (.normal p.month.value,w.heap)

theorem inputs {w} (h : Ready w) (p : Pair) : Inputs w p :=
  ⟨loaded h _,loaded h _,fun ops => ClipWrite.to_number ops _ _,
    fun ops => ClipWrite.to_number ops _ _⟩

def valid (p : Pair) := overflow p.year.value p.month.value && Number.nan.sameValue p.expected

theorem correct {p} (ok : valid p = true) :
    overflow p.year.value p.month.value = true ∧ Epoch.invalid.value = ClipWrite.arg p.expected := by
  rw [valid,Bool.and_eq_true,Number.sameValue_iff] at ok
  exact ⟨ok.1,congrArg ClipWrite.arg ok.2⟩

end JsProof.Test262.DateCarryOverflow

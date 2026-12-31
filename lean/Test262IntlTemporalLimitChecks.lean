import Test262IntlTemporalLimitHeader

/-!
A range string with 19 in the start day omits the redundant search for
an isolated 9. Range parts explicitly assert that end month. Track each
assertion, the minimum year's disjunction and every receiver separately.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTemporalLimit
open Values (Text Number)
open Objects


open Intl.TemporalLimit
open Intl.Options (ascii)
open IntlTemporalEra (Form)

open IntlDateFraction (take immediate arrow)
open JsProof.Test262.Runtime (Lexeme)

inductive Column where
  | year | month | day
  deriving Repr, DecidableEq, Lean.ToExpr

def Column.id : Column → String
  | .year => "year"
  | .month => "month"
  | .day => "day"

structure Step where
  kind : Shape
  high : Bool
  column : Column
  deriving Repr, DecidableEq, Lean.ToExpr

def Step.low (k : Step) := !k.high && decide (k.column = .year)

def columns (m : Form) (s : Shape) (high : Bool) : List Column :=
  let withMonth : Bool := !m.range || m.parts || !high || decide (s = .yearMonth)
  if s = .yearMonth then [.year,.month] else if withMonth then [.year,.month,.day]
    else [.year,.day]

def sites (m : Form) (s : Shape) (high : Bool) :=
  (columns m s high).map (Step.mk s high)

def wanted (m : Form) := shapes.flatMap fun s => sites m s false ++ sites m s true

def Step.result (k : Step) (m : Form) := operandName m k.kind k.high

def Step.message (k : Step) (m : Form) : Text :=
  let key := if m.range && !m.parts && decide (k.kind = .date) && k.high &&
      decide (k.column = .day) then "result" else k.result m
  ascii (key ++ " includes " ++ (if m.range then boundName k.high ++ " " else "") ++
    k.column.id)

def Step.amount (k : Step) : Int :=
  let d := civil k.kind k.high
  match k.column with
  | .year => d.year
  | .month => d.month
  | .day => d.day

def alternative : Int := 1 - (civil .date false).year

def decimal (n : Int) : Text :=
  (if n < 0 then [45] else []) ++ (Nat.toDigits 10 n.natAbs).map Char.toNat

inductive Expect where
  | contains (first : Text) (next : Option Text)
  | equals (selector : Query) (first : Int) (next : Option Int)
  deriving Repr, DecidableEq, Lean.ToExpr

def required (m : Form) (k : Step) : Expect :=
  if m.parts then
    .equals (request m.range k.high (ascii k.column.id)) k.amount
      (if k.low then some alternative else none)
  else .contains (decimal k.amount) (if k.low then some (decimal alternative) else none)

structure Program where
  form : Form
  observed : List Expect
  deriving Repr, Lean.ToExpr

def verify (p : Program) :=
  decide (p.observed = (wanted p.form).map (required p.form))

theorem count (m : Form) : (wanted m).length =
    if m.range && !m.parts then 14 else 16 := by
  rcases m with ⟨r,p⟩
  cases r <;> cases p <;> kernel_rfl

end JsProof.Test262.IntlTemporalLimit

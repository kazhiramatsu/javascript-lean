import Test262TemporalInvalidLex
import ObjectTemporalGuard
import ObjectArrayCreate

/-!
Closed calls that convert a primitive ISO string. The date and date-time
conversions share the non-zoned TemporalDateTimeString goal. Methods
taking a separate plain time convert that argument with TemporalTimeString.
Duration uses an unrelated grammar and cannot enter this fragment.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalInvalid
open Objects Objects.Temporal Values
open TemporalConstruct (Input)
open GeneratorMeta (ascii)

inductive Op where
  | fromString | compare | equals | since | until | withPlainTime | toPlainDateTime | toZonedDateTime
  | round | total | stringify | add | subtract | withFields | toPlainDate
  deriving Repr, DecidableEq, Lean.ToExpr

def Op.name : Op → String
  | .fromString => "from"
  | .compare => "compare"
  | .equals => "equals"
  | .since => "since"
  | .until => "until"
  | .withPlainTime => "withPlainTime"
  | .toPlainDateTime => "toPlainDateTime"
  | .toZonedDateTime => "toZonedDateTime"
  | .round => "round"
  | .total => "total"
  | .stringify => "toString"
  | .add => "add"
  | .subtract => "subtract"
  | .withFields => "with"
  | .toPlainDate => "toPlainDate"

def Op.proto : Op → Bool
  | .fromString | .compare => false
  | _ => true

structure Site where
  family : Family
  op : Op
  deriving Repr, Lean.ToExpr

def Site.target (s : Site) : TemporalBuiltin.Target :=
  .method s.family.name s.op.proto s.op.name

def Site.goal (s : Site) : Option ISO.Goal :=
  match s.op, s.family with
  | .round,_ | .total,_ | .stringify,_ | .add,_ | .subtract,_ | .withFields,_ | .toPlainDate,_ => none
  | _, .duration => none
  | .toZonedDateTime, .date | .toPlainDateTime, .date => some .time
  | .toZonedDateTime, _ | .toPlainDateTime, _ => none
  | .withPlainTime,.dateTime | .withPlainTime,.zonedDateTime => some .time
  | .withPlainTime,_ => none
  | _,.instant => some .instant
  | _,.date | _,.dateTime => some .dateTime
  | _,.time => some .time
  | _,.monthDay => some .monthDay
  | _,.yearMonth => some .yearMonth
  | _,.zonedDateTime => some .zonedDateTime

structure Fixture where
  name : String
  input : Input
  deriving Repr, Lean.ToExpr

/-- Comparison operands are evaluated before *either* conversion. -/
inductive Operand where
  | bound
  | fresh (input : Input)
  deriving Repr, Lean.ToExpr

inductive Attempt where
  | direct
  | offset (mode : Text)
  | compare (badFirst : Bool) (other : Operand)
  | receiver
  | plainTimeBag
  deriving Repr, Lean.ToExpr

def validOffset (m : Text) : Bool :=
  ["use","prefer","ignore","reject"].any (fun x => m == ascii x)

def appropriate (f : Family) (x : Input) : Bool :=
  decide (x.family = f) && x.evaluate.isSome

def initialized (f : Family) : Option Fixture → Bool
  | none => false
  | some b => appropriate f b.input

def available (f : Family) (b : Option Fixture) : Operand → Bool
  | .bound => initialized f b
  | .fresh x => appropriate f x

def Attempt.admitted (s : Site) (b : Option Fixture) : Attempt → Bool
  | .direct => decide (s.op = .fromString)
  | .offset m => decide (s.op = .fromString ∧ s.family = .zonedDateTime) && validOffset m
  | .compare _ other => decide (s.op = .compare) && available s.family b other
  | .receiver => s.op.proto && decide (s.op ≠ .toZonedDateTime) && initialized s.family b
  | .plainTimeBag => decide (s.op = .toZonedDateTime ∧ s.family = .date) && initialized s.family b

/-- Source literals shared by successful and throwing conversion loops. -/
inductive Row where
  | single (arg : Text)
  | pair (arg description : Text)
  | triple (arg zone description : Text)
  deriving Repr, Lean.ToExpr

def Row.arg : Row → Text
  | .single x | .pair x _ | .triple x _ _ => x

def Row.shape : Row → Option Bool
  | .single _ => some false
  | .pair _ _ => some true
  | .triple _ _ _ => none

structure Program where
  site : Site
  binding : Option Fixture
  bindingFirst : Bool
  pairs : Bool
  rows : List Row
  attempts : List Attempt
  deriving Repr, Lean.ToExpr

def prepared (s : Site) (b : Option Fixture) : Bool :=
  b.isNone || initialized s.family b

def fails (s : Site) (x : Text) : Bool :=
  s.goal.any (fun g => ISO.rejects g x)

def Denied (s : Site) (x : Text) : Prop :=
  ∀ g, s.goal = some g → ISO.Blocked g x

theorem denied {s : Site} {x} (ok : fails s x = true) : Denied s x := by
  intro g found
  rw [fails,found] at ok
  exact ISO.blocked ok

def rowOK (s : Site) (pairs : Bool) (x : Row) : Bool :=
  decide (x.shape = some pairs) && fails s x.arg

def check (p : Program) : Bool :=
  p.site.target.admitted && p.site.goal.isSome && prepared p.site p.binding &&
  decide (p.rows.length ≤ Arrays.maxLength) && !p.rows.isEmpty && !p.attempts.isEmpty &&
  p.attempts.all (Attempt.admitted p.site p.binding) && p.rows.all (rowOK p.site p.pairs)

end JsProof.Test262.TemporalInvalid

import ObjectTemporalRelativeRejectArgument
import Test262TemporalPrecision

/-!
Model the operation named by the source. A compare may use the first
operand twice. A total reads relativeTo before unit, and a round reads
largestUnit before relativeTo.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRelativeReject
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.RelativeReject (Form fails Denied dispatch)
open TemporalInvalid (Realm Site Live Row Caught)
open TemporalRound (Point Held Created)
open TemporalPrecision (Pristine Bag)
open GeneratorMeta (V key ascii guarded unpack)

inductive Method where
  | compare | round | total
  deriving Repr, DecidableEq, Lean.ToExpr

def Method.site : Method → Site
  | .compare => ⟨.duration,.compare⟩
  | .round => ⟨.duration,.round⟩
  | .total => ⟨.duration,.total⟩

structure Action where
  method : Method
  unit : Text
  form : Form
  deriving Repr, Lean.ToExpr

def Action.options (a : Action) (x : V) : Bag :=
  .literal <| (.relativeTo,x) :: match a.method with
  | .compare => []
  | .round => [(.largestUnit,.primitive (.text a.unit))]
  | .total => [(.unit,.primitive (.text a.unit))]

def Action.checked (a : Action) :=
  a.method.site.target.admitted && match a.method with
  | .compare => a.unit.isEmpty
  | .round => decide (Options.read false a.unit .largestUnit = .next)
  | .total => true

inductive Source where
  | single (bad : Text)
  | pairs (forOf : Bool) (xs : List Row)
  deriving Lean.ToExpr

structure Program where
  first : Input
  second : Option Input
  action : Action
  source : Source
  deriving Lean.ToExpr

def rowOK (a : Action) (x : Row) :=
  decide (x.shape = some true) && fails a.form x.arg

def Source.checked (a : Action) : Source → Bool
  | .single s => fails a.form s
  | .pairs _ xs => !xs.isEmpty && decide (xs.length ≤ Arrays.maxLength) && xs.all (rowOK a)

def prepared (x : Input) := decide (x.family = .duration) && (TemporalRound.prepare x).isSome

def check (p : Program) :=
  prepared p.first &&
  (match p.second with
  | some x => decide (p.action.method = .compare) && prepared x
  | none => true) && p.action.checked && p.source.checked p.action

end JsProof.Test262.TemporalRelativeReject

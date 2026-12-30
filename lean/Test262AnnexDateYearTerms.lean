import Test262AnnexDateExecution
import Test262DateUtcRead
import Test262NumericTextRules

/-! Evaluate literals before conversion. Missing, explicit undefined,
text and numeric arguments retain different argument lists. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 2100000
namespace JsProof.Test262.AnnexDateYear
open AnnexDate
open Objects Objects.Dates
open GeneratorMeta (V key str num ascii)
open IntrinsicOwn (Reads HasSlot)
open TemporalBuiltin (ValueSlot)
open DateFields (Term)
open DateRealm (Holds Created)
open Objects.Assign (bind_some_iff)

inductive Year where
  | omitted
  | numeric (t : Term)
  | text (s : Values.Text)
  deriving Lean.ToExpr

def Year.args : Year → Option (List V)
  | .omitted => some []
  | .numeric .undef => some [.undef]
  | .numeric t => (DateFields.number t).map fun n => [.primitive (.number n)]
  | .text s => some [.primitive (.text s)]

def numberValue : V → Option Values.Number
  | .primitive .undef => some .nan
  | .primitive (.number n) => some n
  | .primitive (.text s) => NumericText.toNumber s
  | _ => none

inductive Converted : V → Values.Number → Prop where
  | missing : Converted .undef .nan
  | numeric : Converted (.primitive (.number x)) x
  | text : NumericText.Converts s x → Converted (.primitive (.text s)) x

theorem converted {v n} (ok : numberValue v = some n) : Converted v n := by
  cases v with
  | object | symbol => cases ok
  | primitive d =>
    cases d with
    | undef => cases ok;exact .missing
    | number => cases ok;exact .numeric
    | text s => exact .text ((NumericText.toNumber_iff s n).mp ok)
    | _ => cases ok

def Year.eval (arg : Year) : Option Epoch := do
  let args ← arg.args
  return DateFields.truncate (← numberValue (LegacyYear.first args))

def coerce : Coerce S := fun v w =>
  (numberValue v).map (fun n => (.normal (DateFields.truncate n),w))

structure Supplied (arg : Year) (args : List V) (y : Epoch) : Prop where
  inputs : arg.args = some args
  field : ∃ n, Converted (LegacyYear.first args) n ∧ DateFields.truncate n = y

theorem supplied {arg : Year} {y} (ok : arg.eval = some y) (w : World S) :
    ∃ args, Supplied arg args y ∧ coerce (LegacyYear.first args) w = some (.normal y,w) := by
  obtain ⟨args,h,next⟩ := bind_some_iff.mp ok
  obtain ⟨n,read,step⟩ := bind_some_iff.mp next
  cases step
  refine ⟨args,⟨h,n,converted read,rfl⟩,?_⟩
  rw [coerce,read];rfl

structure Comparison where
  expected : Term
  same : Bool
  deriving Lean.ToExpr

def Comparison.test (k : Comparison) (e : Epoch) : Bool :=
  DateUtc.compares ⟨[],k.expected,k.same⟩ e

def Comparison.HoldsAt (k : Comparison) (e : Epoch) : Prop :=
  DateUtc.Compared ⟨[],k.expected,k.same⟩ e

theorem compared {k : Comparison} {e} (ok : k.test e = true) : k.HoldsAt e :=
  DateUtc.compared ok

inductive Operation where
  | get (k : Comparison)
  | result (arg : Year) (returned stored : Comparison)
  | full (arg : Year) (k : Comparison)
  | saved (xs : List Term) (arg : Year) (returned stored : Bool)
  deriving Lean.ToExpr

structure Row where
  init : List Term
  op : Operation
  deriving Lean.ToExpr

abbrev Program := List Row

def matchesSaved (out expected : Epoch) (returned stored : Bool) :=
  let eq := (DateFields.result out).sameValue (DateFields.result expected)
  decide (eq = returned) && decide (eq = stored)

def change (e : Epoch) (arg : Year) :=
  arg.eval.bind fun y => LegacyYear.setYear e y

def perform (e : Epoch) : Operation → Option Bool
  | .get k => do return k.test (← LegacyYear.getYear e)
  | .result arg a b => do
    let x ← change e arg
    return a.test x && b.test x
  | .full arg k => do
    let x ← change e arg
    return k.test (← readUTC (.get false .fullYear) x)
  | .saved xs arg a b => do
    let expected ← build xs
    let x ← change e arg
    return matchesSaved x expected a b

def Row.run (row : Row) := (build row.init).bind fun e => perform e row.op

def check (p : Program) := p.all fun row => (row.run).getD false

end JsProof.Test262.AnnexDateYear

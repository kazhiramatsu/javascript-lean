import Test262TemporalIntlCalendarBrand

/-!
The four parameter forms distinguish direct calendar arguments,
ordinary property bags, paired Duration conversions and options objects.
Only date-bearing families and the three duration entry points qualify.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalIntlCalendar
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Ready)
open TemporalTypes (Part Atom Bag TypeErrorInfo)
open TemporalDurationString (Stored Make allocate)
open TemporalBuiltin (ValueSlot PrototypeSlot Resolved resolved)
open TemporalLex (Reader take word string)
open IntrinsicOwn (Reads)
open Assign (bind_some_iff lengthKey indexKey)
open TemporalStringPrecision (Bound bound)

inductive Method where
  | fromBag | replace | compare | round | total
  deriving DecidableEq, Lean.ToExpr

def Method.name : Method → String
  | .fromBag => "from"
  | .replace => "withCalendar"
  | .compare => "compare"
  | .round => "round"
  | .total => "total"

def Method.instanceCall : Method → Bool
  | .replace | .round | .total => true
  | .fromBag | .compare => false

def Method.relative : Method → Bool
  | .compare | .round | .total => true
  | _ => false

def Method.unit : Method → Option String
  | .round => some "smallestUnit"
  | .total => some "unit"
  | _ => none

structure Site where
  family : Family
  method : Method
  deriving Lean.ToExpr

def Site.target (s : Site) : TemporalBuiltin.Target :=
  .method s.family.name s.method.instanceCall s.method.name

def Site.supported (s : Site) : Bool :=
  match s.method with
  | .fromBag => [.date,.dateTime,.monthDay,.yearMonth,.zonedDateTime].contains s.family
  | .replace => [.date,.dateTime,.zonedDateTime].contains s.family
  | _ => decide (s.family = .duration)

inductive Params where
  | fromBag (f : Family)
  | replace (input : Input)
  | compare (a b : Input)
  | rounding (input : Input) (total : Bool)
  deriving Lean.ToExpr

def Params.site : Params → Site
  | .fromBag f => ⟨f,.fromBag⟩
  | .replace a => ⟨a.family,.replace⟩
  | .compare .. => ⟨.duration,.compare⟩
  | .rounding _ total => ⟨.duration,if total then .total else .round⟩

def Params.ok : Params → Bool
  | .fromBag _ => true
  | .replace a => a.evaluate.isSome
  | .compare a b => (TemporalDurationOperand.value a).isSome && (TemporalDurationOperand.value b).isSome
  | .rounding a _ => (TemporalDurationOperand.value a).isSome

structure Program where
  params : Params
  fields : Bag
  deriving Lean.ToExpr

def Program.site (p : Program) := p.params.site

def check (p : Program) : Bool := p.site.supported && p.params.ok

end JsProof.Test262.TemporalIntlCalendar

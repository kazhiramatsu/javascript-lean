import Test262TemporalOptions
import Test262TemporalDefault

/-!
A source script owns both arrays. An expression inside a method call is
new on every iteration. A reference to a duration binding keeps its
identity, even when the call converts a copy of that duration.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalOverflow
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Ready Live Fixture Op)
open TemporalTypes (Part Stored Clean)
open TemporalConstruct (Input)
open TemporalTypes (Bag Access)
open TemporalDefault (Amount Slot Allocated)
open Values (Number Text)

abbrev Tokens := TemporalLex.Tokens
def lexAll := TemporalOptions.lexAll

inductive Item where
  | temporal (x : Input)
  | fields (xs : Bag)
  | text (x : Text)
  deriving Lean.ToExpr

inductive Argument where
  | duration
  | literal (xs : Bag)
  deriving Lean.ToExpr

inductive Target where
  | method (x : Fixture) (duration : Option Input) (op : TemporalInvalid.Op) (arg : Argument)
  | factory (family : Family) (inputs : List Item)
  deriving Lean.ToExpr

def Target.site : Target → Site
  | .method x _ op _ => ⟨x.input.family,op⟩
  | .factory f _ => ⟨f,.fromString⟩

structure Program where
  target : Target
  options : List Text
  deriving Lean.ToExpr

def suffix (s : Site) :=
  decide (s.family = .zonedDateTime ∧ (s.op = .withFields ∨ s.op = .fromString))

def rejected (x : Text) := decide (Options.read false x .overflow = .outOfRange)

def complete (f : Family) (xs : Bag) :=
  let has := fun k => (TemporalTypes.lookup k xs).isSome
  match f with
  | .monthDay => has .day && has .monthCode
  | .zonedDateTime => has .year && has .month && has .day && has .timeZone
  | _ => TemporalDefault.complete xs f

def fieldsOK (update : Bool) (f : Family) (xs : Bag) :=
  TemporalTypes.calendarOrTime f && TemporalTypes.represents xs update f &&
  (update || complete f xs) &&
  decide (TemporalTypes.scan xs (TemporalTypes.order update f) = some .proceed)

def factoryOK (f : Family) : Item → Bool
  | .temporal x => TemporalTypes.fromBranded f x.family && x.evaluate.isSome
  | .fields xs => fieldsOK false f xs
  | .text x => TemporalTypes.calendarOrTime f && (ISO.convert f x).isSome

def sub (s : Site) := decide (s.op = .subtract)

def validDuration (x : Input) :=
  match x.evaluate with
  | some (.duration _) => true
  | _ => false

def callOK (s : Site) (d : Option Input) : Argument → Bool
  | .duration =>
    match d with
    | none => false
    | some x => TemporalTypes.arithmetic s &&
        (TemporalDefault.Amount.value (sub s) (.instanceOf x)).isSome
  | .literal xs =>
    if s.op = .withFields then fieldsOK true s.family xs
    else TemporalTypes.arithmetic s && TemporalTypes.validDuration xs (sub s)

def bounded (xs : List α) := decide (xs.length ≤ Arrays.maxLength) && !xs.isEmpty

def Target.valid : Target → Bool
  | .method x d op arg =>
    op.proto && x.input.evaluate.isSome && d.all validDuration &&
    callOK ⟨x.input.family,op⟩ d arg
  | .factory f inputs => bounded inputs && inputs.all (factoryOK f)

def check (p : Program) :=
  p.target.site.target.admitted && p.target.valid && bounded p.options &&
    p.options.all rejected

end JsProof.Test262.TemporalOverflow

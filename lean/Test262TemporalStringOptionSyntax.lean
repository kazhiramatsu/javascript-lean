import ObjectTemporalCoerceOptionStops
import Test262TemporalDefaultFields
import Test262TemporalDelta
import Test262TemporalTypes
import Test262TemporalTextRead

/-!
The tested option and the optional companion are independent of the
expected value. The order of declarations is distinct from the order
of the receiver and the second operand at the method call.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStringOption
open Objects Objects.Temporal Objects.Temporal.CoerceOption
open TemporalInvalid (Realm Site Ready Live Fixture)
open Objects.Temporal.Options (Field ascii)
open TemporalConstruct (Input Literal)
open Values (Number Text)

inductive Expected where
  | components (helper : TemporalHelpers.Helper) (xs : List Literal)
  | epoch (n : Int)
  deriving Repr, Lean.ToExpr

inductive InputArg where
  | fields (key : TemporalTypes.Part) (n : Nat)
  | utc
  deriving Lean.ToExpr

def InputArg.op : InputArg → TemporalInvalid.Op
  | .fields .. => .withFields
  | .utc => .toZonedDateTime

def record (k : TemporalTypes.Part) (n : Nat) : TemporalTypes.Bag := [(k,.int n)]

inductive Test where
  | change (arg : InputArg) (expected : Expected)
  | round (view : TemporalRound.View) (expected : TemporalRound.Expect)
  | add (duration : Input) (subtract : Bool) (expected : Expected)
  | display (expected : Text)
  | period (expected : List Literal)
  | total (expected : Int)
  | pair (second : Input) (first since : Bool) (expected : List Literal)
  deriving Lean.ToExpr

structure Program where
  input : Input
  test : Test
  bag : CoerceOption.Bag
  reply : Text
  deriving Lean.ToExpr

def Test.op : Test → TemporalInvalid.Op
  | .round .. | .period .. => .round
  | .add _ sub _ => if sub then .subtract else .add
  | .change arg _ => arg.op
  | .display .. => .stringify
  | .total .. => .total
  | .pair _ _ since _ => if since then .since else .until

def Program.site (p : Program) : Site := ⟨p.input.family,p.test.op⟩

def Test.kind : Test → Options.Kind
  | .round .. | .period .. => .round
  | .change .utc _ => .interpret
  | .change (.fields ..) _ => .patch
  | .add .. => .addition
  | .display .. => .display
  | .total .. => .total
  | .pair .. => .difference

def Test.defaultMode : Test → Rounding.Mode
  | .round .. | .period .. => .halfExpand
  | .display .. | .total .. => .trunc
  | .change .. | .pair .. | .add .. => .trunc

def plan (k : Options.Kind) (f : Family) (field : Field) : Plan :=
  let xs := (Options.readOrder k f).getD []
  let pre := xs.takeWhile (fun s => decide (s ≠ .get field))
  ⟨k,pre,xs.drop (pre.length+1)⟩

def Program.plan (p : Program) := TemporalStringOption.plan p.test.kind p.input.family p.bag.field

def Program.spelling (p : Program) :=
  (p.bag.lookup p.reply .roundingMode).getD (ascii p.test.defaultMode.name)

def Program.unitValue (p : Program) :=
  let field := if p.bag.field = .largestUnit then Field.largestUnit else Field.smallestUnit
  match p.test with
  | .display .. => some ((p.bag.lookup p.reply .smallestUnit).getD (ascii "auto"))
  | .change .. => some p.reply
  | .add .. => p.bag.lookup p.reply .overflow
  | .total .. => p.bag.lookup p.reply .unit
  | _ => p.bag.lookup p.reply field

theorem member (p : Program) : p.site.op.proto = true := by
  change p.test.op.proto = true
  cases p.test with
  | round | display | period | total => rfl
  | change extra _ => cases extra <;> rfl
  | add _ sub _ => cases sub <;> rfl
  | pair _ _ since _ => cases since <;> rfl

end JsProof.Test262.TemporalStringOption

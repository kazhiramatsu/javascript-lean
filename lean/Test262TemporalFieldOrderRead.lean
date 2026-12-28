import Test262TemporalFieldOrderAccess
import Test262TemporalRecordFields

/-!
Closed object arguments to Temporal constructors' static from
methods and corresponding prototype with methods. The two paths
agree on the preparation of the supplied field values. Only the
latter has a branded receiver.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 22000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFieldOrder
open Objects Objects.Temporal
open Objects.Temporal.Observed
open TemporalInvalid (Realm Site Ready Live Fixture Op)
open Objects.Temporal.Options (Field Step Group Measure ascii)
open Values (Number Text)

open TemporalLex (take)
open Objects.Temporal.FieldOrder
open TemporalTypes (Part)
abbrev Tokens := TemporalLex.Tokens
def lexAll := TemporalInvalid.lexAll

inductive Origin where
  | factory (type : Family)
  | update (obj : Fixture)
  deriving Lean.ToExpr

def Origin.site : Origin → Site
  | .factory f => ⟨f,.fromString⟩
  | .update value => ⟨value.input.family,.withFields⟩

def Origin.ok : Origin → Bool
  | .factory _ => true
  | .update value => TemporalInvalid.appropriate value.input.family value.input

structure Program where
  expected : List Text
  bag : Bag
  origin : Origin
  argument : TemporalTypes.Bag
  deriving Lean.ToExpr

def Program.site (p : Program) := p.origin.site

def Program.labels (p : Program) : List Objects.Value :=
  p.expected.map fun s => .primitive (.text s)

def parse (ts : Tokens) : Option Program := do
  let ((expected,props),t) ← TemporalObserved.Read.arrays ts
  let obj := TemporalObserved.Read.fixture "instance" t
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "RangeError",.comma,
    .word "function",.lp,.rp,.lc] ((obj.map Prod.snd).getD t)
  let (origin,t) ← match obj with
    | some (receiver,_) => do
      let t ← take [.word "instance",.dot,.word "with",.lp] t
      pure (Origin.update receiver,t)
    | none => do
      let (f,t) ← TemporalLex.family t
      pure (Origin.factory f,← take [.dot,.word "from",.lp] t)
  let (args,t) ← TemporalTypes.Read.literal t
  TemporalObserved.Read.tail (← take [.comma] t)
  return ⟨expected,props,origin,args⟩

def permitted (p : Program) : List Part :=
  if p.site.family = .time then [.hour]
  else if p.site.op.proto then [.monthCode]
  else TemporalRecord.allowed p.site.family

def Program.order (p : Program) : List Part :=
  TemporalTypes.order p.site.op.proto p.site.family

def dateParts (f : Family) (xs : TemporalTypes.Bag) : Bool :=
  (decide (f = .monthDay) || (TemporalRecord.year xs).isSome) &&
  (decide (f = .yearMonth) || (TemporalRecord.day xs).isSome) &&
  (decide (f ≠ .zonedDateTime) || (TemporalTypes.lookup .timeZone xs).isSome)

def required (p : Program) : Bool :=
  match p.site.family with
  | .instant | .duration => false
  | .time => true
  | f => p.site.op.proto || dateParts f p.argument

end JsProof.Test262.TemporalFieldOrder

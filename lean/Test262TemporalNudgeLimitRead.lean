import Test262TemporalAccessorRead
import ObjectTemporalNudgeLimitWindow
import Test262TemporalDisplayRound
import Test262TemporalRoundObject
import ObjectGlobalBindingRules

/-!
Keep the omitted month default specific to year-month receivers. Check
both argument bindings, the arrow's line terminator and the absence of
any additional statements or options.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalNudgeLimit
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalLex (take Reader word string arrow)
open TemporalInvalid (Site Realm Live Ready Caught)
open TemporalPrecision (Pristine Bag Seen)
open TemporalRound (Point Held Created Converted)
open Objects.Temporal.Options (Field Measure Step)
open GeneratorMeta (ascii key V)
open Objects.Temporal.NudgeLimit (largest Failed)
open TopLevel (Env globalWrite)

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalAccessor.lexAll

structure Program where
  left : Input
  right : Input
  increment : Nat
  smallest : Option Text
  since : Bool
  deriving Lean.ToExpr

def parse (ts : Tokens) : Option Program := do
  let (x,t) ← TemporalConstruct.construct (← take [.word "var",.word "from",.eq] ts)
  let (y,t) ← TemporalConstruct.construct (← take [.semi,.word "var",.word "to",.eq] t)
  let ⟨.js (.number k),_⟩::t ← take [.semi,.word "var",.word "options",.eq,.lc,
    .word "roundingIncrement",.colon] t | none
  let (u,t) ← if let some t := take [.comma,.word "smallestUnit",.colon] t then do
      let (s,t) ← string t
      pure (some s,t)
    else pure (none,t)
  let t ← arrow (← take [.rc,.semi,.word "assert",.dot,.word "throws",.lp,.word "RangeError",
    .comma,.lp,.rp] t)
  let (op,t) ← word (← take [.word "from",.dot] t)
  guard (op = "since" ∨ op = "until")
  let [] ← take [.lp,.word "to",.comma,.word "options",.rp,.rp,.semi] t | none
  return ⟨x,y,k,u,decide (op = "since")⟩

def Program.site (p : Program) : Site := ⟨p.left.family,if p.since then .since else .until⟩

def Program.bag (p : Program) : Bag :=
  let base : TemporalPrecision.Entries := [(Field.roundingIncrement,.primitive (.number (.ofNat p.increment)))]
  .literal <| match p.smallest with
  | none => base
  | some s => (.smallestUnit,.primitive (.text s))::base

def Program.month (p : Program) : Bool :=
  match p.smallest with
  | none => decide (p.left.family = Family.yearMonth)
  | some s => decide (Options.unitName s = some Measure.month)

def group : Family → Options.Group
  | .date => .dates
  | .yearMonth => .months
  | _ => .all

def Program.allowed (p : Program) :=
  let f := p.left.family
  decide ((f = .date ∨ f = .dateTime ∨ f = .yearMonth) ∧ p.right.family = f) &&
  p.site.target.admitted && p.month && (group f).contains .month &&
  decide (Options.readOrder .difference f = some (Options.diff (group f))) &&
  decide (p.increment ≤ 1000000000 ∧
    Increment.read (some (.ofNat p.increment)) = some p.increment)

def check (p : Program) :=
  p.allowed && (TemporalRound.prepare p.left).any fun a =>
    (TemporalRound.prepare p.right).any fun b =>
      NudgeLimit.check p.left.family a.payload b.payload p.increment

end JsProof.Test262.TemporalNudgeLimit

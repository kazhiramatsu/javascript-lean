import Test262TemporalDurationTables
import Test262TemporalDefault
import Test262TemporalAccessorRead
import Test262TemporalLargeShift

/-!
Distinguish an inline factory call from an existing object reference,
a duration string and an ordinary property bag. Local identifiers are
disjoint from constructors, helpers and other free variables.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalShiftSeries
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalLex (take Reader word string)
open TemporalInvalid (Live Site Realm)
open TemporalHelpers (Helper)
open TemporalTypes (Bag Part Clean Access duration durationKeys negateDuration)
open TemporalDurationString (Stored Make allocate fresh lookup Env)
open TemporalDurationTables (site Advanced step advanced)
open TemporalStringPrecision (Bound bound)
open GeneratorMeta (key ascii V)

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalAccessor.lexAll

inductive Init where
  | direct (source : TemporalAccessor.Source)
  | span (s : Text)
  | fields (f : Family) (xs : Bag)
  deriving Lean.ToExpr

def Init.family : Init → Family
  | .direct s => s.family
  | .span _ => .duration
  | .fields f _ => f

inductive Base where
  | variableRef (name : String)
  | inlineValue (init : Init)
  deriving Lean.ToExpr

inductive Operand where
  | object (arg : Base)
  | span (s : Text)
  | record (xs : Bag)
  deriving Lean.ToExpr

structure Call where
  receiver : Base
  sub : Bool
  arg : Operand
  deriving Lean.ToExpr

structure Query where
  result : Option String
  call : Call
  fn : Helper
  expected : List Literal
  deriving Lean.ToExpr

inductive Command where
  | bind (name : String) (init : Init)
  | assertFields (q : Query)
  deriving Lean.ToExpr

structure Program where
  family : Family
  steps : List Command
  deriving Lean.ToExpr

namespace Read

def name : Reader String := fun ts => do
  let (n,t) ← word ts
  guard (["instance","plainTime","date","time","datetime","duration","duration1","duration2",
    "duration3","duration4","negativeDuration","d","d1","d2","less","tenDays","tenMinutes",
    "jan31","nov94","jun13","diff","lastMonth","dt","earlier","later","result","result1",
    "result2","result3","result4","result5","result6","resultString","resultPropBag",
    "resultNegative","subtractWithDuration","t1","t2"].contains n)
  return (n,t)

def init : Reader Init := fun ts => do
  if let some (x,t) := TemporalConstruct.construct ts then return (.direct (.construct x),t)
  let (f,t) ← TemporalLex.family ts
  let t ← take [.dot,.word "from",.lp] t
  if let some (s,t) := string t then
    let x : Init := if f = .duration then .span s else .direct (.fromISO f s)
    return (x,← take [.rp] t)
  let (xs,t) ← TemporalTypes.Read.literal t
  return (.fields f xs,← take [.rp] t)

def base : Reader Base := fun ts => do
  if let some (x,t) := name ts then return (.variableRef x,t)
  let (x,t) ← init ts
  return (.inlineValue x,t)

def operand : Reader Operand := fun ts => do
  if let some (x,t) := string ts then return (.span x,t)
  if let some (xs,t) := TemporalTypes.Read.literal ts then return (.record xs,t)
  let (x,t) ← base ts
  return (.object x,t)

end Read

end JsProof.Test262.TemporalShiftSeries

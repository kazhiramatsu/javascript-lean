import Test262TemporalShiftSeriesRead

/-!
Validate every literal and read, admit exactly one receiver family,
and preserve earlier local declarations across helper calls. The result
binding cannot be reused as an input. Unsupported expressions and
empty observations fail the check.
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
variable {S : Type} {w t u z h : World S} {r : Realm} {e : Env} {g f : Family}
variable {x y : Payload} {a : Init} {d : Duration} {i j k l : ObjectId} {strict sub : Bool}
variable {b : Base} {arg : Operand} {q : Query} {p : Program} {xs : Bag} {text : Text}

def safe : TemporalTypes.Atom → Bool
  | .int n => decide (n.natAbs ≤ 2^53)
  | _ => false

/-- Singular fields in a duration argument are unrecognized. They are
still installed on the literal, but never requested by the conversion. -/
def exact (xs : Bag) :=
  xs.all (fun pair => safe pair.2) &&
  TemporalTypes.admissible (.minute :: .month :: durationKeys) xs &&
  durationKeys.any (fun k => (TemporalTypes.lookup k xs).isSome) &&
  decide (TemporalTypes.scan xs durationKeys = some .proceed)

def record (xs : Bag) : Option Duration :=
  if exact xs && (duration xs).valid then some (duration xs) else none

def span (s : Text) : Option Duration :=
  (DurationLiteral.parse s).bind fun d => if d.valid then some d else none

def Init.run : Init → Option Payload
  | .direct a => a.evaluate
  | .span s => (TemporalShiftSeries.span s).map Payload.duration
  | .fields .duration xs => (record xs).map Payload.duration
  | .fields f xs => TemporalDefault.fields f false xs TemporalDefault.initial

def Init.eval (f : Family) (a : Init) : Option Payload := do
  guard (a.family = f ∨ a.family = .duration)
  let x ← a.run
  guard (x.family = a.family ∧ x.valid = true)
  return x

def Base.eval (f : Family) (e : Env) : Base → Option Payload
  | .variableRef n => TemporalDurationString.lookup e n
  | .inlineValue a => a.eval f

def Operand.eval (f : Family) (e : Env) : Operand → Option Duration
  | .object v => do
    let .duration d ← v.eval f e | none
    return d
  | .span s => TemporalShiftSeries.span s
  | .record xs => TemporalShiftSeries.record xs

def negatable (sub : Bool) (d : Duration) :=
  d.valid && (!sub || (negateDuration d).valid)

def Query.pass (f : Family) (e : Env) (q : Query) : Bool :=
  (site f q.call.sub).target.admitted && decide (q.fn.family = f) &&
    (q.call.receiver.eval f e).any fun x =>
      decide (x.family = f) && (q.call.arg.eval f e).any fun d =>
        negatable q.call.sub d && (step q.call.sub d x).any fun y =>
          TemporalHelpers.check y q.fn q.expected

def loop (f : Family) (e : Env) (seen : Bool) : List Command → Bool
  | [] => seen
  | .bind n init :: tail =>
    fresh e n && (init.eval f).any fun x => loop f ((n,some x)::e) seen tail
  | .assertFields q :: tail =>
    q.pass f e && (TemporalDurationString.reserve e q.result).any fun next => loop f next true tail

def enabled (f : Family) :=
  decide (f = .date ∨ f = .dateTime ∨ f = .time ∨ f = .yearMonth ∨ f = .duration)

def check (p : Program) := enabled p.family && loop p.family [] false p.steps

end JsProof.Test262.TemporalShiftSeries

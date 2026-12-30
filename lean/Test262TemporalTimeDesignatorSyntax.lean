import ObjectTemporalTimeDesignatorClassify
import Test262TemporalZoneBag
import Test262TemporalLeap

/-!
The pinned helpers return two arrays. One includes a mapped copy with
ISO calendar annotations. Every call has its own expectation, including
those whose result is discarded. The default fixed difference uses the
unrounded nanoseconds of both PlainTime values.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalTimeDesignator
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (key V ascii)
open TemporalInvalid (Site Realm Live Fixture Attempt Operand Op text)
open TemporalText (Expect Bound Returned)
open TemporalLeap (Entered Copies)
open TemporalInfinity (Sequence)
open Objects.Temporal.TimeDesignator (Verdict classify classified Derivation)

def overlaps : List Text :=
  (["2021-12","2021-12[-12:00]","1214","0229","1130","12-14","12-14[-14:00]",
    "202112","202112[UTC]"] : List String).map ascii

def difficult : List Text := overlaps ++ overlaps.map (· ++ ascii "[u-ca=iso8601]")

def distinct : List Text :=
  (["2021-13","202113","2021-13[-13:00]","202113[-13:00]","0000-00","000000",
    "0000-00[UTC]","000000[UTC]","120000","1314","13-14","1232","0230","0631",
    "0000","00-00","1200","2020-0101"] : List String).map ascii

inductive Goal where
  | raises
  | completes
  | check (e : Expect)
  deriving Lean.ToExpr

structure Action where
  arg : Attempt
  goal : Goal
  deriving Lean.ToExpr

def Action.step (a : Action) : TemporalLeap.Step := ⟨false,a.arg,none⟩

def Action.helper (a : Action) :=
  match a.goal with
  | .check e => e.usesHelper
  | _ => false

inductive Scenario where
  | single (x : Text) (steps : List Action)
  | list (xs : List Text) (steps : List Action)
  | mixed (reject accept space plain : List Action)
  deriving Lean.ToExpr

def Scenario.helper : Scenario → Bool
  | .single _ steps | .list _ steps => steps.any Action.helper
  | .mixed .. => true

structure Program where
  site : Site
  binding : Option Fixture
  scenario : Scenario
  deriving Lean.ToExpr

def enabled (s : Site) :=
  TemporalLeap.permitted s && decide (s.goal = some .time)

def reading (t : Time) : ISO.Reading := ⟨.time t,.utc⟩

def compare (b : Option Fixture) (other : Operand) (first : Bool) (t : Time) :
    Option ISO.Result := do
  let .time q ← TemporalRecord.other b other | none
  let a := (t.ns : Int)
  let c := (q.ns : Int)
  return .comparison (if first then TemporalZoneBag.cmp a c else TemporalZoneBag.cmp c a)

def distance (s : Site) (b : Option Fixture) (t : Time) : Option ISO.Result := do
  let v ← TemporalRecord.other b .bound
  let d ← Exact.compute (decide (s.op = .since)) .hour v (.time t)
  return .value ⟨.duration d,.utc⟩

def invoke (s : Site) (b : Option Fixture) (a : Attempt) (t : Time) : Option ISO.Result :=
  match a with
  | .compare first other => compare b other first t
  | .receiver =>
    if s.op = .since ∨ s.op = .until then distance s b t
    else TemporalLeap.invoke s b a (reading t)
  | _ => TemporalLeap.invoke s b a (reading t)

def observed (a : ISO.Result) : Goal → Bool
  | .raises => false
  | .completes => true
  | .check e => TemporalText.matchesAnswer none e a

def matchGoal (s : Site) (b : Option Fixture) (a : Action) : Verdict → Bool
  | .bad _ => match a.goal with | .raises => true | _ => false
  | .ok t => (invoke s b a.arg t).any fun v => v.valid && observed v a.goal

def test (s : Site) (b : Option Fixture) (x : Text) (a : Action) :=
  a.arg.admitted s b && TemporalLeap.useReject s a.step && (classify x).any (matchGoal s b a)

def checkSteps (s : Site) (b : Option Fixture) (xs : List Action) (x : Text) :=
  !xs.isEmpty && xs.all (test s b x)

def Scenario.check (s : Site) (b : Option Fixture) : Scenario → Bool
  | .single x xs => checkSteps s b xs x
  | .list args xs => decide (0 < args.length ∧ args.length ≤ Arrays.maxLength) &&
      args.all (checkSteps s b xs)
  | .mixed deny accept space plain =>
    difficult.all (fun x => checkSteps s b deny x && checkSteps s b accept (84::x) &&
      checkSteps s b space (32::x)) && distinct.all (checkSteps s b plain)

def check (helpers : Bool) (p : Program) :=
  enabled p.site && TemporalInvalid.prepared p.site p.binding &&
    decide (p.scenario.helper = helpers) && p.scenario.check p.site p.binding

end JsProof.Test262.TemporalTimeDesignator

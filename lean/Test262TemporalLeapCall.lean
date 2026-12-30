import ObjectTemporalLeapSource
import Test262TemporalRecordEntry

/-!
A conversion failure and an observed exception must coincide. For a normal call,
compute the return value before inspecting the expected fields or epoch.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalLeap
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Leap
open TemporalInvalid (Site Realm Live Fixture Attempt Operand Ready Op)
open TemporalText (Expect Bound)
open GeneratorMeta (key V ascii)

structure Step where
  reject : Bool
  call : Attempt
  expect : Option Expect
  deriving Lean.ToExpr

structure Block where
  src : Source
  steps : List Step
  deriving Lean.ToExpr

structure Program where
  site : Site
  binding : Option Fixture
  blocks : List Block
  deriving Lean.ToExpr

def argument (s : Site) : Family :=
  match s.op with
  | .withPlainTime | .toPlainDateTime | .toZonedDateTime => .time
  | _ => s.family

def permitted (s : Site) :=
  s.goal.isSome &&
  match s.op with
  | .compare | .since | .until => decide (s.family ≠ .monthDay)
  | .fromString | .equals | .withPlainTime | .toPlainDateTime | .toZonedDateTime => true
  | _ => false

def useReject (s : Site) (x : Step) : Bool :=
  match x.call with
  | .offset _ => false
  | _ => !x.reject || decide (s.op = Op.fromString ∧ s.family ≠ Family.instant)

def invoke (s : Site) (b : Option Fixture) (a : Attempt) (v : ISO.Reading) :
    Option ISO.Result :=
  match a with
  | .direct => some (.value v)
  | .compare first x => do
    let other : ISO.Reading := ⟨← TemporalRecord.other b x,.utc⟩
    if first then ISO.compareEqual v other else ISO.compareEqual other v
  | .receiver | .plainTimeBag => do
    let base : ISO.Reading := ⟨← TemporalRecord.other b .bound,.utc⟩
    TemporalText.applyMember s.op base v
  | .offset _ => none

def usesHelper (step : Step) := step.expect.any Expect.usesHelper

def test (s : Site) (b : Option Fixture) (src : Source) (x : Step) :=
  x.call.admitted s b && useReject s x &&
    match convert (argument s) x.reject src,x.expect with
    | some none,none => true
    | some (some v),some e =>
      (invoke s b x.call v).any (fun a => a.valid && TemporalText.matchesAnswer none e a)
    | _,_ => false

def safe (s : Site) (b : Option Fixture) (block : Block) :=
  !block.steps.isEmpty && block.steps.all (test s b block.src)

def check (helpers : Bool) (p : Program) :=
  permitted p.site && TemporalInvalid.prepared p.site p.binding &&
  !p.blocks.isEmpty && (p.blocks.any (fun u => u.steps.any usesHelper) == helpers) &&
  p.blocks.all (safe p.site p.binding)

inductive Outcome (s : Site) (b : Option Fixture) (src : Source) (x : Step) : Option Expect → Option ISO.Result → Prop where
  | range : Conversion (argument s) x.reject src none → Outcome s b src x none none
  | normal {v e a} : Conversion (argument s) x.reject src (some v) →
      invoke s b x.call v = some a → a.valid = true → TemporalText.matchesAnswer none e a = true →
      Outcome s b src x (some e) (some a)

structure Checked (s : Site) (b : Option Fixture) (src : Source) (x : Step) : Prop where
  admitted : x.call.admitted s b = true
  option : useReject s x = true
  answer : ∃ a, Outcome s b src x x.expect a

variable {src : Source} {s : Site} {b : Option Fixture} {x : Step}

theorem checked (ok : test s b src x = true) : Checked s b src x := by
  obtain ⟨both,answer⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨call,opt⟩ := Bool.and_eq_true_iff.mp both
  refine ⟨call,opt,?_⟩
  split at answer
  next hit exp => rw [exp]; exact ⟨_,.range (converted hit)⟩
  next v e hit exp =>
    cases eq : invoke s b x.call v <;> rw [eq] at answer
    · cases answer
    obtain ⟨valid,matchOK⟩ := Bool.and_eq_true_iff.mp answer
    rw [exp]
    exact ⟨_,.normal (converted hit) eq valid matchOK⟩
  next => cases answer

theorem Outcome.helper {fn xs v} (out : Outcome s b src x (some (.helper fn xs)) (some (.value v))) :
    TemporalHelpers.Matches v.payload fn xs := by
  cases out with
  | normal _ _ _ obs => exact TemporalHelpers.matches_check obs

end JsProof.Test262.TemporalLeap

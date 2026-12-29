import Test262TemporalEpochConvert

/-!
The difference unit is hours for a time and days for an ISO date or
date-time. Check recombination independently of the observed duration.
Equality, conversion and time replacement use the ordinary method rules.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalEpoch
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Epoch
open TemporalInvalid (Op Site Realm Live Ready Attempt Fixture)
open TemporalText (Expect Bound)
open GeneratorMeta (key V ascii)
open TemporalRound (Point)
open TemporalLeap (argument permitted invoke useReject Entered Copies)
open Rounding (Civil)

structure Step where
  call : Attempt
  expect : Expectation
  deriving Lean.ToExpr

def Step.raw (x : Step) : TemporalLeap.Step := ⟨false,x.call,none⟩

def unit (f : Family) : Options.Measure := if f = .time then .hour else .day

def answer (s : Site) (b : Option Fixture) (a : Attempt) (v : ISO.Reading) : Option ISO.Result :=
  if s.op = .since ∨ s.op = .until then do
    let base ← TemporalRecord.other b .bound
    let d ← Exact.compute (s.op == .since) (unit s.family) base v.payload
    return .value ⟨.duration d,.utc⟩
  else invoke s b a v

inductive Answer (s : Site) (b : Option Fixture) (a : Attempt) (v : ISO.Reading) :
    ISO.Result → Prop where
  | difference : (s.op = .since ∨ s.op = .until) →
      TemporalRecord.other b .bound = some base →
      Exact.Result (s.op == .since) (unit s.family) base v.payload d →
      Answer s b a v (.value ⟨.duration d,.utc⟩)
  | call : ¬ (s.op = .since ∨ s.op = .until) → invoke s b a v = some out → Answer s b a v out

variable {s : Site} {b : Option Fixture} {p : Point} {x : Step} {out : ISO.Result} {v : ISO.Reading}

theorem answered {a} (ok : answer s b a v = some out) : Answer s b a v out := by
  unfold answer at ok
  split at ok
  next op =>
    obtain ⟨_,base,ok⟩ := Exact.next ok
    obtain ⟨_,diff,ok⟩ := Exact.next ok
    cases ok
    exact .difference op base (Exact.computed diff)
  next op => exact .call op ok

def test (s : Site) (b : Option Fixture) (v : ISO.Reading) (x : Step) : Bool :=
  x.call.admitted s b && useReject s x.raw &&
    (answer s b x.call v).any fun a => a.valid && observed a x.expect

structure Checked (s : Site) (b : Option Fixture) (v : ISO.Reading) (x : Step)
    (out : ISO.Result) : Prop where
  admitted : x.call.admitted s b = true
  options : useReject s x.raw = true
  computed : Answer s b x.call v out
  valid : out.valid = true
  matchesResult : observed out x.expect = true

theorem checked (ok : test s b v x = true) : ∃ a, Checked s b v x a := by
  obtain ⟨both,result⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨call,opts⟩ := Bool.and_eq_true_iff.mp both
  cases hit : answer s b x.call v <;> rw [hit] at result
  · cases result
  · obtain ⟨valid,obs⟩ := Bool.and_eq_true_iff.mp result
    exact ⟨_,call,opts,answered hit,valid,obs⟩

theorem helper {a fn vs} (ok : observed (.value a) (.standard (.helper fn vs)) = true) :
    TemporalHelpers.Matches a.payload fn vs := TemporalHelpers.matches_check ok

end JsProof.Test262.TemporalEpoch

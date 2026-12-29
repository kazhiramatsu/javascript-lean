import Test262TemporalPrecisionCall

/-!
A binding keeps the identity of its Temporal instance across every
subsequent call. A fresh inline constructor is distinct from an earlier
object with the same slots. The time factory accepts only the ISO
time-only spelling with no offset in this fragment.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPrecision
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRound (Point)
open TemporalInvalid (Realm Site Live)
open TemporalOptions (Clean fieldKey)
open Objects.Temporal.Options (Measure Field)
open Objects.Temporal.Rounding (Mode)
open GeneratorMeta (V key ascii)
open TemporalRound (Held Created)
open Precision (Fields Settings)

inductive Source where
  | constructor (input : Input)
  | fromTime (raw : Text)
  | fromDate (raw : Text)
  deriving Repr, Lean.ToExpr

def Source.family : Source → Family
  | .constructor x => x.family
  | .fromTime _ => .time
  | .fromDate _ => .date

def Source.point : Source → Option Point
  | .constructor x => TemporalRound.prepare x
  | .fromDate raw => do
    let (d,[]) ← ISO.date raw | none
    let p := Payload.date d
    guard p.valid
    return ⟨p,0⟩
  | .fromTime raw => do
    let ⟨none,some t,.absent⟩ ← ISO.timeOnly raw | none
    let p := Payload.time t
    guard p.valid
    return ⟨p,0⟩

inductive Built : Source → Point → Prop where
  | constructor : TemporalRound.Converted x p → Built (.constructor x) p
  | fromDate : ISO.date raw = some (d,[]) →
      (Payload.date d).valid = true → Built (.fromDate raw) ⟨.date d,0⟩
  | fromTime : ISO.timeOnly raw = some ⟨none,some t,.absent⟩ →
      (Payload.time t).valid = true → Built (.fromTime raw) ⟨.time t,0⟩

theorem built {source : Source} {p} (ok : source.point = some p) :
    Built source p ∧ p.payload.family = source.family ∧ p.payload.valid = true := by
  cases source with
  | constructor x =>
    have h := TemporalRound.converted (x := x) ok
    exact ⟨.constructor h,h.family,h.valid⟩
  | fromDate raw =>
    rw [Source.point] at ok
    obtain ⟨⟨d,tail⟩,read,ok⟩ := Exact.next ok
    cases tail with
    | cons => cases ok
    | nil =>
      obtain ⟨_,good,rest⟩ := Exact.next ok
      cases rest
      exact ⟨.fromDate read (GeneratorMeta.guarded good),rfl,GeneratorMeta.guarded good⟩
  | fromTime raw =>
    rw [Source.point] at ok
    obtain ⟨a,e,ok⟩ := Exact.next ok
    obtain ⟨d,time,o⟩ := a
    cases d with
    | some => cases ok
    | none =>
      cases time with
      | none => cases ok
      | some t =>
        cases o <;> try cases ok
        obtain ⟨_,good,rest⟩ := Exact.next ok
        cases rest
        exact ⟨.fromTime e (GeneratorMeta.guarded good),rfl,GeneratorMeta.guarded good⟩

abbrev Env (α : Type) := List (String × α)

def get (x : String) : Env α → Option α
  | [] => none
  | (y,v)::t => if x = y then some v else get x t

inductive Bound (r : Realm) (w : World S) : Env Point → Env ObjectId → Prop
  | nil : Bound r w [] []
  | cons : Held r w p i → Bound r w xs ys → Bound r w ((x,p)::xs) ((x,i)::ys)

variable {S : Type} {r : Realm} {w t : World S} {env : Env Point} {loc : Env ObjectId}

theorem Bound.more (h : Bound r w env loc) (ext : w.extendsHeap t) :
    Bound r t env loc := by
  induction h with
  | nil => exact .nil
  | cons held _ ih => exact .cons (held.more ext) ih

theorem Bound.fetch {x p} (h : Bound r w env loc) (hit : get x env = some p) :
    ∃ i, get x loc = some i ∧ Held r w p i := by
  induction h with
  | nil => cases hit
  | @cons a i xs ys y held _ ih =>
    rw [get] at hit
    by_cases same : x = y
    · rw [ite_eq_left same] at hit
      cases hit
      exact ⟨i,by rw [get,ite_eq_left same],held⟩
    rw [ite_eq_right same] at hit
    obtain ⟨j,read,ok⟩ := ih hit
    exact ⟨j,by rw [get,ite_eq_right same,read],ok⟩

end JsProof.Test262.TemporalPrecision

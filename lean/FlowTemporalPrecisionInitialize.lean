import FlowTemporalPrecisionCall

/-!
Recover each introductory binding from the source literal. Constructor
arguments satisfy the execution relation's exactness predicate, and ISO
date or clock forms have no ignored suffix or unconsumed annotation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPrecisionComposition
open Objects Objects.Temporal TemporalPrecision
open GeneratorMeta (V key ascii)
open TemporalInvalid (Site Live)
open TemporalRound (Point Held Created)
open TemporalDelta (Pair site operand)
open TemporalConstruct (Literal)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open Values (Text)
open Precision (Fields Settings)
variable {S : Type} {w t u v z : World S} {r : TemporalInvalid.Realm}
  {strict helper since : Bool} {p : TemporalPrecision.Program}
  {sys : Machine S} {i j k fn : ObjectId} {a b : Point}
  {q : Query} {s : Settings} {bag : Bag} {d : Duration} {f : Family}
  {ctx : Context} {loc dest : Env ObjectId}

open TemporalAccessorComposition (precise exact_args)
open TemporalDeltaComposition (spawn spawn_iff)
open TemporalInvalidComposition (test_step)
variable {arg : TemporalConstruct.Input} {src : Source}

def convert (arg : TemporalConstruct.Input) : Option Point :=
  if arg.args.all precise then
    match TemporalRound.convert arg with
    | none => none
    | some a => if a.payload.family = arg.family ∧ a.payload.valid then some a else none
  else none

theorem converted_iff :
    convert arg = some a ↔ TemporalRound.Converted arg a := by
  rw [convert]
  constructor
  · intro run
    split at run
    · next exacts =>
      split at run
      · cases run
      · next found =>
        split at run
        · next good =>
          cases run
          exact ⟨exact_args.mp exacts,found,good.1,good.2⟩
        · cases run
    · cases run
  · intro h
    rw [ite_eq_left (exact_args.mpr h.arguments),h.conversion]
    dsimp only
    rw [ite_eq_left (And.intro h.family h.valid)]

def value : Source → Option Point
  | .constructor input => convert input
  | .fromDate raw => (Source.fromDate raw).point
  | .fromTime raw => (Source.fromTime raw).point

theorem built_iff : value src = some a ↔ Built src a := by
  constructor
  · cases src with
    | constructor => exact fun h => .constructor (converted_iff.mp h)
    | fromDate raw => exact fun h => (built (source := .fromDate raw) h).1
    | fromTime raw => exact fun h => (built (source := .fromTime raw) h).1
  · intro h
    cases h with
    | constructor ok => exact converted_iff.mpr ok
    | fromDate hit valid =>
      rw [value,Source.point,hit]
      dsimp only [_root_.Bind.bind,Option.bind]
      rw [valid]; rfl
    | fromTime hit valid =>
      rw [value,Source.point,hit]
      dsimp only [_root_.Bind.bind,Option.bind]
      rw [valid]; rfl

def initial (ctx : Context) (r : TemporalInvalid.Realm) (src : Source) : Code S ObjectId :=
  seq (ensure (decide (src.family = ctx.family))) <|
    match value src with
    | none => .blocked "invalid Temporal input"
    | some a => spawn r a

theorem initial_iff : Flow.Runs sys (initial ctx r src) w i t ↔
    src.family = ctx.family ∧ ∃ a, Built src a ∧ Created r w a i t := by
  rw [initial,test_step,decide_eq_true_eq]
  refine and_congr_right' ⟨?_,?_⟩
  · intro run
    cases hit : value src <;> rw [hit] at run
    · cases run
    exact ⟨_,built_iff.mp hit,spawn_iff.mp run⟩
  · rintro ⟨_,h,made⟩
    rw [built_iff.mpr h]
    exact spawn_iff.mpr made

end JsProof.Test262.TemporalPrecisionComposition

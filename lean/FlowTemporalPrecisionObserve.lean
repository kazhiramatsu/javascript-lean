import FlowTemporalPrecisionCompute

/-!
Separate the helper's ten-field observation from explicit getters. In a
getter list, inspect each name and numeric value in source order. Numeric
exactness uses binary64 equality, as required by the execution relation.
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

open TemporalInvalidComposition (test_step)
open TemporalDeltaComposition (assertDuration helper_iff)
variable {arg : String × Int} {fields more : List (String × Int)} {exp : Expect}

def getter (d : Duration) (p : String × Int) : Code S Unit :=
  seq (ensure (TemporalFields.exactInt p.2)) <|
    ensure (decide (Projection.duration d p.1 = some (.integer p.2)))

def Getter (d : Duration) (p : String × Int) : Prop :=
  (Literal.integer p.2).Exact ∧ Projection.duration d p.1 = some (.integer p.2) ∧
    (Projection.Scalar.integer p.2).value = (Literal.integer p.2).value

theorem getter_iff :
    Flow.Runs sys (getter d arg) w () t ↔ Getter d arg ∧ w = t := by
  rw [getter,test_step,TemporalFields.integer_iff,ensure_iff,decide_eq_true_eq,
    Getter,and_iff_left (show (Projection.Scalar.integer arg.2).value =
      (Literal.integer arg.2).value from rfl),and_assoc]

def getters (d : Duration) (fields : List (String × Int)) : Code S Unit :=
  Flow.Series.compile (getter d) fields

theorem getters_iff :
    Flow.Runs sys (getters d fields) w () t ↔ (∀ arg ∈ fields, Getter d arg) ∧ w = t := by
  induction fields with
  | nil =>
    rw [getters,Flow.Series.empty]
    exact (and_iff_right (fun _ h => by cases h)).symm
  | cons p ps ih =>
    rw [getters,Flow.Series.cons]
    constructor
    · rintro ⟨_,r,tail⟩
      obtain ⟨got,rfl⟩ := getter_iff.mp r
      obtain ⟨all,eq⟩ := ih.mp tail
      refine ⟨?_,eq⟩
      intro item h
      cases h with
      | head => exact got
      | tail _ h => exact all item h
    · rintro ⟨all,rfl⟩
      exact ⟨_,getter_iff.mpr ⟨all _ (.head _),rfl⟩,ih.mpr ⟨fun _ h => all _ (.tail _ h),rfl⟩⟩

theorem getters_append :
    TemporalWorld.Trace (getters d (fields ++ more)) w () t ↔
      ∃ u, TemporalWorld.Trace (getters d fields) w () u ∧
        TemporalWorld.Trace (getters d more) u () t :=
  Flow.Series.trace_append

def checkOutput (d : Duration) : Expect → Code S Unit
  | .helper fields => assertDuration d fields
  | .getters fields => seq (ensure (!fields.isEmpty)) (getters d fields)

theorem output_iff : Flow.Runs sys (checkOutput d exp) w () t ↔ Observed d exp ∧ w = t := by
  cases exp with
  | helper fields =>
    rw [checkOutput,helper_iff]
    exact and_congr_left' ⟨.helper,fun ok => by cases ok; assumption⟩
  | getters fields =>
    rw [checkOutput,test_step,Bool.not_eq_true',getters_iff,← and_assoc]
    refine and_congr_left' ⟨fun ⟨ok,h⟩ => .getters ok h,?_⟩
    intro seen
    cases seen with
    | getters ok read => exact ⟨ok,read⟩

end JsProof.Test262.TemporalPrecisionComposition

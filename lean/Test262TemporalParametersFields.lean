import Test262TemporalParametersExecute
import Test262IntrinsicTypeRules

/-!
Compare every helper field using the original values, including
the sign of a Number zero. An explicit month-day reference year
replaces the helper default, with the same month and day.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalParameters
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalHelpers (Helper)
open TemporalInvalid (Realm)
open TemporalTypes (TypeErrorInfo)
open TemporalNewRequired (Home)
open TemporalRelations (Pending)
open TopLevel (Goal Env)

variable {S : Type} {w u : World S} {e b : Env} {s : Seed} {g : Goal} {h : Helper}
  {r : Realm} {err : TypeErrorInfo} {strict : Bool} {v : Payload} {i : ObjectId} {x : Row}

inductive Matched (h : Helper) (xs : List Literal) : Payload → Option Int → Prop where
  | standard {p} : TemporalHelpers.Matches p h xs → Matched h xs p none
  | reference {d : Date} : Literal.Exact (.integer d.year) →
      TemporalHelpers.Matches (.monthDay {d with year := 1972}) h xs →
      Matched h xs (.monthDay d) (some d.year)

theorem matched {xs y} (ok : ordinary v h xs y = true) : Matched h xs v y := by
  cases y with
  | none => exact .standard (TemporalHelpers.matches_check ok)
  | some y =>
    cases v <;> try cases ok
    simp only [ordinary,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨rfl,safe⟩,fields⟩ := ok
    exact .reference (Literal.exact_value safe) (TemporalHelpers.matches_check fields)

theorem positive {xs : List Atom} (ok : xs.all Atom.positiveZero = true) :
    xs.map Atom.raw = (xs.map Atom.input).map Literal.value := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    rw [List.map_cons,List.map_cons,List.map_cons,ih tail]
    cases x with
    | normal => rfl
    | negZero => cases head

structure Inspected (strict : Bool) (s : Seed) (h : Helper) (x : Row)
    (e : Env) (w : World S) (i : ObjectId) (v : Payload) : Prop where
  slot : w.internal i = some v
  objectType : x.objectCheck = true → ∀ calls : IntrinsicType.Callability, calls i = false →
    IntrinsicType.typeOf calls (.object i) = GeneratorMeta.str "object"
  arguments : Evaluated (.script strict) e w s x.fields
  values : (x.fields.expand s).map Atom.raw = (expected s x).map Literal.value
  observation : Matched h (expected s x) v x.referenceYear
  calendar : x.calendarCheck = true →
    Projection.read v "calendarId" = some (.text (ascii "iso8601"))

theorem inspected (strict : Bool) (slot : w.internal i = some v)
    (seed : Ready e w s) (allowed : Legal s x.fields)
    (ok : matchesFields v h s x = true) : Inspected strict s h x e w i v := by
  simp only [matchesFields,Bool.and_eq_true] at ok
  refine ⟨slot,?_,eval _ seed allowed,positive ok.1.1,matched ok.1.2,?_⟩
  · intro _ calls ordinary
    rw [IntrinsicType.typeOf,ordinary]
    rfl
  · intro active
    have cal := ok.2
    rw [active] at cal
    exact of_decide_eq_true cal

end JsProof.Test262.TemporalParameters

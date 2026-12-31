import Test262IntlTemporalEraRead
import Test262IntlTemporalEraEpoch
import ObjectIntlTemporalEraScan

/-!
The observed prefix and the expected Boolean are decoded separately from
the computed values. Locale premises describe the first numeric part,
Gregorian era labels, and shared date fields of the UTC interval. The
remainder and number of components are quantified rather than pinned.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTemporalEra
open Values (Text Number)
open Objects


open Intl.TemporalEra
open Intl.Options (ascii)
open Temporal (World Family Payload)
open TemporalConstruct (Literal Input)


open Intl.DatePlain (Entry render)

def first : Payload → Option Entry
  | .date d | .dateTime d _ | .yearMonth d | .monthDay d =>
    some ⟨.column .month,decimal d.month⟩
  | .time t => some ⟨.column .hour,decimal ((t.hour+11)%12+1)⟩
  | _ => none

theorem leading (m : Form) (s) : first (sample m (.plain s) false) = some (start s) := by
  cases s <;> try rfl
  cases m with | mk range parts => cases range <;> rfl

def expected (m : Form) (k : Subject) : Observation :=
  if m.parts then .era k.keep
  else match k with
    | .plain s => .begins (Intl.TemporalEra.head s)
    | .instant => if m.range then .legacyPrefix else .legacySame

def observed (m : Form) (k : Subject) : Observation → Prop
  | .begins x => m.parts = false ∧
    ∃ item, first (sample m k false) = some item ∧ ∀ rest, starts (render (item :: rest)) x
  | .era x => m.parts = true ∧
    ∀ xs, Shape k xs → xs.length ≤ Arrays.maxLength →
      answer xs = x ∧ ∀ layout, Scan layout (Iteration.Indexed.start (Intl.DatePlain.heap xs) 0 .value)
        1 xs x
  | .legacySame => m.parts = false ∧ m.range = false ∧
    Dates.Construct (.millis 0) (.finite 0) ∧ sample m k false = .instant 0 ∧
    ∀ f, f (solve k) ((0 : Int) / 1000000) = loc f
  | .legacyPrefix => m.parts = false ∧ m.range = true ∧ k = .instant ∧ EpochPair m ∧
    ∀ (r : Intl.DateCollapse.Policy), r.digits = none → Intl.DateCollapse.gap r = true →
      Intl.DateCollapse.collapses r (epoch 0) (epoch 1) = true ∧
      ∀ date rest, starts (render (date ++ rest)) (render date)

structure Satisfied (m : Form) (k : Subject) (x : Observation) : Prop where
  values : Provided m k
  scheduled : x = expected m k
  outcome : observed m k x

theorem satisfies (m k) : Satisfied m k (expected m k) := by
  refine ⟨provided m k,rfl,?_⟩
  unfold expected
  cases h : m.parts with
  | true => exact ⟨h,fun xs shape size => ⟨matched shape,complete shape size⟩⟩
  | false =>
    cases k with
    | plain s =>
      exact ⟨h,_,leading m s,clock s⟩
    | instant =>
      cases r : m.range with
      | false => exact ⟨h,r,madeZero.1,rfl,zeroSame⟩
      | true => exact ⟨h,r,rfl,epochPair m,fun p d g => ⟨(cancels p d).mpr g,extendsDate⟩⟩

inductive Trace (m : Form) : List Subject → List Observation → Prop where
  | done : Trace m [] []
  | step : Satisfied m k x → Trace m ks xs → Trace m (k::ks) (x::xs)

theorem traced (m : Form) (ks) : Trace m ks (ks.map (expected m)) := by
  induction ks with
  | nil => exact .done
  | cons k ks ih => exact .step (satisfies m k) ih

def verify (p : Program) := decide (p.assertions = kinds.map (expected p.form))

structure Passed (p : Program) : Prop where
  init : Initialized p.form.utc
  calendars : calendar p.form (.plain .yearMonth) = some gregory ∧
    calendar p.form (.plain .monthDay) = some gregory ∧ Temporal.CalendarId.known gregory = true
  statements : Trace p.form kinds p.assertions

theorem verified {p} (ok : verify p = true) : Passed p := by
  rw [verify,decide_eq_true_eq] at ok
  refine ⟨initialized _,matchRequired _,?_⟩
  rw [ok];exact traced ..

end JsProof.Test262.IntlTemporalEra

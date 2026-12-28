import Test262TemporalSubclassCall

/-!
The callback runs against independently calculated slot data. A
ZonedDateTime's nine civil fields are checked by conversion back to
epoch nanoseconds after applying the returned offset. This distinguishes
moving the instant from changing the time zone.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalSubclass
open Objects Objects.Temporal
open TemporalConstruct (Input Literal)
open GeneratorMeta (ascii key V)
open Values (Text)

inductive Expect where
  | helper (fn : TemporalHelpers.Helper) (fields : List Literal)
  | dated (fn : TemporalHelpers.Helper) (fields : List Literal) (calendar : Text)
  | epoch (n : Int)
  | civil (n : Int) (d : Date) (t : Time) (calendar : Option Text)
  deriving Repr, Lean.ToExpr

def wall (n : Int) (z : ZoneString.Zone) : Int :=
  n + ZoneString.minutes z * 60 * nsPerSecond

/-- ISO-only payloads of these two families expose calendarId. -/
def dateCalendar : Payload → Option Text
  | .date _ | .dateTime .. => some (ascii "iso8601")
  | _ => none

def callback (y : ResultValue) : Expect → Bool
  | .helper fn fields => TemporalHelpers.check y.payload fn fields
  | .dated fn fields calendar => TemporalHelpers.check y.payload fn fields &&
      decide (dateCalendar y.payload = some calendar)
  | .epoch n => match y.payload with
    | .instant x => decide (x = n)
    | _ => false
  | .civil n d t cal => match y.payload with
    | .zonedUTC x => decide (x = n ∧ d.dateTime t = true ∧ d.utc t = wall n y.zone ∧
      (cal = none ∨ cal = some (ascii "iso8601")))
    | _ => false

inductive Observed (y : ResultValue) : Expect → Prop where
  | helper {fn fields} : TemporalHelpers.Matches y.payload fn fields →
      Observed y (.helper fn fields)
  | dated {fn fields calendar} : TemporalHelpers.Matches y.payload fn fields →
      dateCalendar y.payload = some calendar → Observed y (.dated fn fields calendar)
  | instant {n} : y.payload = .instant n → Observed y (.epoch n)
  | zoned {n d t c} : y.payload = .zonedUTC n → d.dateTime t = true →
      d.utc t = wall n y.zone → (c = none ∨ c = some (ascii "iso8601")) →
      Observed y (.civil n d t c)

theorem observed {y e} (ok : callback y e = true) : Observed y e := by
  cases e with
  | helper => exact .helper (TemporalHelpers.matches_check ok)
  | dated =>
    rw [callback,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact .dated (TemporalHelpers.matches_check ok.1) ok.2
  | epoch n =>
    rw [callback] at ok
    cases h : y.payload <;> rw [h] at ok <;> try cases ok
    rename_i x
    have eq : x = n := of_decide_eq_true ok
    exact .instant (eq ▸ h)
  | civil n d t c =>
    rw [callback] at ok
    cases h : y.payload <;> rw [h] at ok <;> try cases ok
    rename_i x
    change decide (x = n ∧ d.dateTime t = true ∧ d.utc t = wall n y.zone ∧
      (c = none ∨ c = some (ascii "iso8601"))) = true at ok
    obtain ⟨eq,a,b,cc⟩ := of_decide_eq_true ok
    exact .zoned (eq ▸ h) a b cc

structure Program where
  request : Request
  expect : Expect
  deriving Repr, Lean.ToExpr

def check (p : Program) :=
  match p.request.execute with
  | none => false
  | some y => callback y p.expect

structure Computed (p : Program) (base : Option Payload) (y : ResultValue) : Prop where
  listed : ∃ m, m ∈ p.request.table ∧
    m.owner = p.request.owner ∧ m.key = p.request.method
  exactNumbers : ∀ a, a ∈ p.request.arg.values → a.Exact
  preparation : p.request.prepare = some base
  invoked : p.request.invoke base = some y
  correctFamily : y.payload.family = p.request.family
  valid : y.payload.valid = true
  result : Observed y p.expect

theorem computed {p} (ok : check p = true) : ∃ base y, Computed p base y := by
  cases outcome : p.request.execute with
  | none => rw [check,outcome] at ok; cases ok
  | some y =>
    rw [check,outcome] at ok
    unfold Request.execute at outcome
    split at outcome
    · next allowed =>
      rw [Bool.and_eq_true] at allowed
      split at outcome
      · cases outcome
      · next base pre =>
        split at outcome
        · cases outcome
        · next z invoke =>
          split at outcome
          · next good =>
            cases outcome
            exact ⟨base,y,TemporalBuiltin.selected allowed.1,TemporalConstruct.exact_args allowed.2,
              pre,invoke,good.1,good.2,observed ok⟩
          · cases outcome
    · cases outcome

variable {p : Program} {b : Option Payload} {y : ResultValue}

theorem Computed.unique {c z} (a : Computed p b y) (d : Computed p c z) :
    b = c ∧ y = z := by
  have same := Option.some.inj (a.preparation.symm.trans d.preparation)
  subst c
  exact ⟨rfl,Option.some.inj (a.invoked.symm.trans d.invoked)⟩

theorem Computed.static (a : Computed p b y) (s : p.request.init = none) : b = none := by
  have h := a.preparation
  rw [Request.prepare,s] at h
  cases h
  rfl

theorem Computed.instanceData {xs} (a : Computed p b y) (s : p.request.init = some xs) :
    ∃ v, b = some v ∧ (Input.mk p.request.family xs).Valid v := by
  have h := a.preparation
  rw [Request.prepare,s] at h
  change (Input.evaluate ⟨_,xs⟩).map some = some b at h
  cases input : Input.evaluate ⟨p.request.family,xs⟩ with
  | none => rw [input] at h; cases h
  | some v =>
    rw [input] at h
    cases h
    exact ⟨v,rfl,TemporalConstruct.valid input⟩

end JsProof.Test262.TemporalSubclass

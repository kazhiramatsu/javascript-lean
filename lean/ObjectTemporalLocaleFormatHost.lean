import ObjectTemporalLocaleFormatLayout

/-!
The host supplies the selected calendar and partitioned text. Keep
every text choice abstract. Partial dates require an exact calendar
match even for ISO. Other dates permit ISO as a fallback.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.LocaleFormat
open Values (Number Text)
open Objects.Temporal.Options (ascii)

inductive Calendar where
  | iso | resolved (locale : Language) | gregory
  deriving DecidableEq, Lean.ToExpr

def supported (c : Calendar) (q : Request) : Bool :=
  match c with
  | .iso => true
  | .resolved loc => !q.iso && decide (loc = q.locale)
  | .gregory => !q.iso && decide (q.locale = .gregorianEnglish)

def accepts (f : Family) (c : Calendar) (q : Request) : Bool :=
  match f,c with
  | .yearMonth,.iso | .monthDay,.iso => q.iso
  | _,_ => supported c q

structure Host where
  localeCalendar : Language → Text
  available : CalendarId.Host
  selected : ∀ loc, available.has (localeCalendar loc) = true
  gregorian : localeCalendar .gregorianEnglish = ascii "gregory"
  parts : Request → Payload → List Text
  durationParts : Language → Duration → List Text

def Calendar.id (env : Host) : Calendar → Text
  | .iso => ISO.isoId
  | .gregory => ascii "gregory"
  | .resolved l => env.localeCalendar l

def Request.calendar (env : Host) (q : Request) :=
  if q.iso then ISO.isoId else env.localeCalendar q.locale

theorem selected (env : Host) (c : Calendar) : env.available.has (c.id env) = true := by
  cases c with
  | iso => exact env.available.mandatory
  | gregory =>
    change env.available.has (ascii "gregory") = true
    rw [← env.gregorian]
    exact env.selected _
  | resolved l => exact env.selected _

theorem matches_selected (env : Host) {c : Calendar} {q : Request} (ok : supported c q = true) :
    c = .iso ∨ c.id env = q.calendar env := by
  cases c with
  | iso => exact .inl rfl
  | resolved l =>
    obtain ⟨no,eq⟩ := Bool.and_eq_true_iff.mp ok
    have same : l = q.locale := of_decide_eq_true eq
    have iso := Bool.not_eq_true' _ |>.mp no
    rw [same,Request.calendar,iso]
    exact .inr rfl
  | gregory =>
    obtain ⟨no,eq⟩ := Bool.and_eq_true_iff.mp ok
    have same : q.locale = .gregorianEnglish := of_decide_eq_true eq
    have iso := Bool.not_eq_true' _ |>.mp no
    rw [Request.calendar,iso,same,ite_eq_right Bool.false_ne_true,env.gregorian]
    exact .inr rfl

def compatible (env : Host) (f : Family) (c : Calendar) (q : Request) :=
  c.id env = q.calendar env ∨
    (c = .iso ∧ f ≠ .monthDay ∧ f ≠ .yearMonth)

theorem compatible_of_accepts (env : Host) {f : Family} {c : Calendar} {q : Request}
    (ok : accepts f c q = true) : compatible env f c q := by
  by_cases eq : c = .iso
  · subst c
    cases f <;> first | exact .inr ⟨rfl,by decide,by decide⟩ |
      (have yes : q.iso = true := ok
       unfold compatible Request.calendar
       rw [ite_eq_left yes]
       exact .inl rfl)
  have good : supported c q = true := by
    cases c <;> cases f <;> first | exact ok | exact False.elim (eq rfl)
  exact .inl ((matches_selected env good).resolve_left eq)

def format (env : Host) (q : Request) (v : Payload) : Text :=
  match v with
  | .duration d => (env.durationParts q.locale d).flatten
  | _ => (env.parts q (target v)).flatten

theorem instant (env : Host) (q : Request) (ns : Int) :
    format env q (.zonedUTC ns) = format env q (.instant ns) := rfl

end JsProof.Objects.Temporal.LocaleFormat

import ObjectTemporalRenderISO
import ObjectTemporalCalendarId

/-!
CalendarName controls two distinct choices. Hiding the annotation still
leaves the reference year or day visible for non-ISO partial dates.
The host must expose the Gregorian calendar for these Intl programs.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.CalendarRender
open Values (Number Text)
open Options (ascii)

inductive Name where
  | iso | gregorian
  deriving Lean.ToExpr, DecidableEq

def Name.id : Name → Text
  | .iso => ascii "iso8601"
  | .gregorian => ascii "gregory"

def Intl (h : CalendarId.Host) := h.has Name.gregorian.id = true

theorem supported {h : CalendarId.Host} (ok : Intl h) (n : Name) :
    h.has n.id = true := by
  cases n
  · exact h.mandatory
  · exact ok

theorem available : Intl CalendarId.all := by unfold Intl; decide

inductive Show where
  | auto | always | never | critical
  deriving Lean.ToExpr, DecidableEq

def option : Option Text → Option Show
  | none => some .auto
  | some s =>
    if s = ascii "auto" then some .auto
    else if s = ascii "always" then some .always
    else if s = ascii "never" then some .never
    else if s = ascii "critical" then some .critical
    else none

def visible (n : Name) : Show → Bool
  | .always | .critical => true
  | .auto => decide (n ≠ .iso)
  | .never => false

def annotation (n : Name) (s : Show) : Text :=
  if visible n s then
    (if s = .critical then ascii "[!" else ascii "[") ++ ascii "u-ca=" ++ n.id ++ ascii "]"
  else []

def full (n : Name) (s : Show) := decide (n ≠ .iso) || visible n s

def base (n : Name) (s : Show) (v : Payload) : Option Text :=
  match v with
  | .yearMonth d | .monthDay d =>
    if full n s then some (Render.date d) else Render.encode .auto v
  | .date .. | .dateTime .. | .zonedUTC .. => Render.encode .auto v
  | _ => none

def display (n : Name) (s : Show) (v : Payload) : Option Text := do
  let value ← base n s v
  return value ++ annotation n s

theorem gregorian_full (s : Show) (d : Date) :
    display .gregorian s (.yearMonth d) = some (Render.date d ++ annotation .gregorian s) ∧
    display .gregorian s (.monthDay d) = some (Render.date d ++ annotation .gregorian s) := by
  exact ⟨rfl,rfl⟩

theorem hidden (n : Name) (v : Payload) : display n .never v = base n .never v := by
  unfold display
  cases base n .never v with
  | none => rfl
  | some t =>
    change some (t ++ []) = some t
    rw [List.append_nil]

theorem iso_auto (d : Date) :
    display .iso .auto (.yearMonth d) = Render.encode .auto (.yearMonth d) ∧
    display .iso .auto (.monthDay d) = Render.encode .auto (.monthDay d) := by
  exact ⟨hidden .iso (.yearMonth d),hidden .iso (.monthDay d)⟩

end JsProof.Objects.Temporal.CalendarRender

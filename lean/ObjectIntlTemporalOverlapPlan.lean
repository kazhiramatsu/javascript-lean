import ObjectIntlTemporalEraFields

/-!
Temporal proposal §§15.4.1 and 15.6.1–2. Separate base style
formats from requests rematched with a smaller set of allowed fields.
Component options use the shared GetDateTimeFormat projection. The
selected short date and long time fields are locale-data premises.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.TemporalOverlap
open DatePlain (Shape)
open DateConflict (Field)


inductive Setting where
  | short | year | day | long | hour | month | combined
  deriving Repr, DecidableEq, Lean.ToExpr

def Setting.id : Setting → String
  | .short => "dateStyle"
  | .year => "year"
  | .day => "day"
  | .long => "timeStyle"
  | .hour => "hour"
  | .month => "month"
  | .combined => "monthHour"

def Setting.items : Setting → List (String × String)
  | .short => [("dateStyle","short")]
  | .long => [("timeStyle","long")]
  | .year => [("year","numeric")]
  | .day => [("day","2-digit")]
  | .month => [("month","2-digit")]
  | .hour => [("hour","2-digit")]
  | .combined => [("month","2-digit"),("hour","2-digit")]

def Setting.options (s : Setting) :=
  s.items ++ [("calendar","iso8601"),("timeZone","America/Vancouver")]

def Setting.style : Setting → Bool
  | .short | .long => true
  | _ => false

def Setting.fields : Setting → List Field
  | .short => [.year,.month,.day]
  | .long => [.period,.hour,.minute,.second,.zone]
  | .year => [.year]
  | .day => [.day]
  | .month => [.month]
  | .hour => [.hour]
  | .combined => [.month,.hour]

def eligible (s : Setting) (shape : Shape) : Bool :=
  match shape with
  | .dateTime => true
  | .time => decide (s = .long)
  | _ => decide (s = .short)

def allowed : Shape → List Field
  | .date => [.weekday,.era,.year,.month,.day]
  | .yearMonth => [.era,.year,.month]
  | .monthDay => [.month,.day]
  | .time => DatePlain.times
  | .dateTime => [.weekday,.era,.year,.month,.day] ++ DatePlain.times

inductive Source where
  | base (s : Setting)
  | rematch (s : Setting)
  | components
  deriving Repr, DecidableEq, Lean.ToExpr

structure Plan where
  source : Source
  fields : List Field
  deriving Repr, DecidableEq, Lean.ToExpr

def adjust (s : Setting) (shape : Shape) : Plan :=
  if s.fields.all (allowed shape).contains then ⟨.base s,s.fields⟩
  else ⟨.rematch s,(allowed shape).filter s.fields.contains⟩

def initial (s : Setting) : Plan := ⟨if s.style then .base s else .components,s.fields⟩

def project (s : Setting) : TemporalEra.Kind → Option Plan
  | .instant => some (initial s)
  | .plain shape =>
    if s.style then
      if eligible s shape then some (adjust s shape) else none
    else (DatePlain.get shape false ⟨s.fields,none⟩).map fun req => ⟨.components,req.fields⟩

theorem retained {s : Setting} {shape} (yes : s.fields.all (allowed shape).contains = true) :
    adjust s shape = ⟨.base s,s.fields⟩ := by rw [adjust,yes];rfl

theorem adjusted {s : Setting} {shape} (conflict : s.fields.all (allowed shape).contains = false) :
    adjust s shape = ⟨.rematch s,(allowed shape).filter s.fields.contains⟩ := by
  rw [adjust,conflict];rfl

theorem noHit (s : Setting) (shape) : project s (.plain shape) = none ↔
    (s.style = true ∧ eligible s shape = false) ∨
    (s.style = false ∧ (shape.required.filter s.fields.contains).isEmpty = true) := by
  cases s <;> cases shape <;> decide +kernel

theorem yearMonth : project .short (.plain .yearMonth) =
    some ⟨.rematch .short,[.year,.month]⟩ := rfl

theorem unzoned : project .long (.plain .time) = project .long (.plain .dateTime) ∧
    project .long (.plain .time) =
      some ⟨.rematch .long,[.period,.hour,.minute,.second]⟩ := ⟨rfl,rfl⟩

theorem splitMonthAndHour (shape) :
    project .combined (.plain shape) = some (initial (match shape with
      | .time => .hour | .dateTime => .combined | _ => .month)) := by
  cases shape <;> rfl

end JsProof.Objects.Intl.TemporalOverlap

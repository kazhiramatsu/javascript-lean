import ObjectTemporalCalendarId
import ObjectTemporalCivilRead

/-!
The two alias rows of CLDR 48 common/bcp47/calendar.xml used in the
Temporal calendar probes. A successful lookup supplies both the original
identifier and the canonical one. Availability is explicit. Other host
identifiers remain outside this fragment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000
namespace JsProof.Objects.Temporal.Alias
open Values (Text)

def ascii (s : String) : Text := s.toByteArray.data.toList.map UInt8.toNat

inductive Id where
  | iso | civil | alem
  deriving DecidableEq, Repr, Lean.ToExpr

def Id.name : Id → String
  | .iso => "iso8601"
  | .civil => "islamic-civil"
  | .alem => "ethioaa"

def Id.system : Id → Option Civil.System
  | .iso => none
  | .civil => some (.fixed .civil)
  | .alem => some (.fixed .ethioaa)

theorem Id.provider {c : Id} {s : Civil.System} (h : c.system = some s) :
    s.name = c.name ∧ Civil.ofName c.name = some s := by
  cases c <;> cases h <;> exact ⟨rfl,rfl⟩

inductive Spelling where
  | standard (c : Id) | islamicc | ethiopicAmeteAlem
  deriving DecidableEq, Repr, Lean.ToExpr

def Spelling.name : Spelling → String
  | .standard c => c.name
  | .islamicc => "islamicc"
  | .ethiopicAmeteAlem => "ethiopic-amete-alem"

def Spelling.canonical : Spelling → Id
  | .standard c => c
  | .islamicc => .civil
  | .ethiopicAmeteAlem => .alem

def matchName (id : Text) : Option Spelling :=
  if id = ascii "iso8601" then some (.standard .iso) else
  if id = ascii "islamic-civil" then some (.standard .civil) else
  if id = ascii "ethioaa" then some (.standard .alem) else
  if id = ascii "islamicc" then some .islamicc else
  if id = ascii "ethiopic-amete-alem" then some .ethiopicAmeteAlem else none

def identify (src : Text) := matchName (src.map ISO.lowerASCII)

theorem spelling {id : Text} {s : Spelling} (h : matchName id = some s) :
    id = ascii s.name := by
  unfold matchName at h
  split at h
  · cases h; assumption
  split at h
  · cases h; assumption
  split at h
  · cases h; assumption
  split at h
  · cases h; assumption
  split at h
  · cases h; assumption
  cases h

theorem canonical (id : Id) :
    identify (ascii id.name) = some (.standard id) := by cases id <;> decide

theorem fixed {src : Text} {s : Spelling} (h : identify src = some s) :
    (identify (ascii s.canonical.name)).map Spelling.canonical =
      (identify src).map Spelling.canonical := by
  rw [h,canonical]
  rfl

theorem available (s : Spelling) : CalendarId.all.has (ascii s.name) = true := by
  cases s with
  | standard id => cases id <;> decide
  | _ => decide

structure Resolved (env : CalendarId.Host) (src : Text) (c : Id) : Prop where
  accepts : CalendarId.Accepts env true src
  spelling : ∃ s : Spelling, src.map ISO.lowerASCII = ascii s.name ∧ s.canonical = c
  canonical : identify (ascii c.name) = some (.standard c)
  available : env.has (ascii c.name) = true

def resolve (src : Text) : Option Id :=
  if ISO.valueOK src then (identify src).map Spelling.canonical else none

theorem resolved {src : Text} {c : Id} (ok : resolve src = some c) :
    Resolved CalendarId.all src c := by
  unfold resolve at ok
  split at ok
  next valid =>
    cases h : identify src with
    | none => rw [h] at ok; cases ok
    | some s =>
      rw [h] at ok
      cases ok
      have key := spelling h
      exact ⟨⟨src,.bare rfl valid,key.symm ▸ available s⟩,
        ⟨s,key,rfl⟩,canonical _,available (.standard s.canonical)⟩
  next => cases ok

end JsProof.Objects.Temporal.Alias

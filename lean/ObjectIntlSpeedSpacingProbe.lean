import ObjectIntlSpeedPattern
import ObjectIntlSpeedSpacingData
import ObjectIntlSpeedRealm

/-!
testIntlNumberFormat.js, getUnitSeparators. Record exactly the indexes
of unit pieces, read the literal immediately after an initial unit and
immediately before a final unit. The one-unit probe and later calls share
one spacing policy per display. A short pattern has no prefix slot.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.SpeedSpacing
open Values (Text)
open Speed
open Sign (Parts Site)
open Options (ascii)
def request (s : Text) : Option Place :=
  if s = tag .ja then some .japan else if s = tag .zh then some .taiwan else none

theorem requested {s p} (h : request s = some p) : s = tag p.locale := by
  unfold request at h
  split at h
  next yes => cases h;exact yes
  next =>
    split at h
    next yes => cases h;exact yes
    next => cases h

def indices (i : Nat) : Parts → List Nat
  | [] => []
  | (k,_)::more =>
    if k = ascii "unit" then i :: indices (i+1) more else indices (i+1) more

def literalAt (ps : Parts) (i : Nat) : Text :=
  match (ps.drop i).head? with
  | some (k,v) => if k = ascii "literal" then v else []
  | none => []

def extract (ps : Parts) : Option Spacing := do
  let ids := indices 0 ps
  let first ← ids.head?
  let last ← ids.getLast?
  let pre := if first = 0 then literalAt ps 1 else []
  let post := if last+1 = ps.length ∧ last ≠ 0 then literalAt ps (last-1) else []
  return ⟨pre,post⟩

def gaps (w : Width) (sp : Spacing) : Spacing :=
  if w = .long then sp else ⟨[],sp.after⟩

def probe (l : Place) (w : Width) (sp : Spacing) := parts l.locale .speed w .probe sp

theorem measured (l : Place) (w : Width) (sp : Spacing) :
    extract (probe l w sp) = some (gaps w sp) := by
  obtain ⟨a,b⟩ := sp
  cases l <;> cases w <;> cases a <;> cases b <;> rfl

theorem has_unit (l w sp) : indices 0 (probe l w sp) ≠ [] := by
  intro empty
  have result := measured l w sp
  unfold extract at result
  rw [empty] at result
  contradiction

structure Probe (l : Place) (w : Width) (sp : Spacing) : Prop where
  init : Speed.Created l.locale .speed w
  sample : Rounded .probe
  indicesNonempty : indices 0 (probe l w sp) ≠ []
  seen : extract (probe l w sp) = some (gaps w sp)

theorem probed (l w sp) : Probe l w sp :=
  ⟨Speed.created _ _ _,rounded _,has_unit _ _ _,measured _ _ _⟩

end JsProof.Objects.Intl.SpeedSpacing

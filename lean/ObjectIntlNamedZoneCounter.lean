import ObjectIntlNamedZoneProjection

/-!
Contrast the conditional proof with another execution. On the edition
path project [[PrimaryIdentifier]]. For the legacy extension add one
non-IANA alias to the comparison inventory. This is sufficient to locate
the first failure. It is not part of the normative registry.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.NamedZone
open Values (Text)
open Options (ascii)
open Catalogue (Zone Zones)
open Temporal.ISO (zoneName zoneOffset)

def want (f : Form) (s : Text) : Option Text :=
  match f with
  | .bad | .legacy => none
  | .utc => some (uppercase s)
  | .links | .etc => some s

def other (f : Form) (s : Text) :=
  select .primary s (if f = .legacy then record "ACT" "Australia/Darwin"::table else table)

inductive Observation where
  | endOfList
  | failure (before : Nat) (name : Text) (expected actual : Option Text)
  deriving Repr, DecidableEq, Lean.ToExpr

def expected : Form → Observation
  | .bad | .utc => .endOfList
  | .legacy => .failure 0 (ascii "ACT") none (some (ascii "Australia/Darwin"))
  | .links => .failure 2 (ascii "Australia/Canberra")
      (some (ascii "Australia/Canberra")) (some (ascii "Australia/Sydney"))
  | .etc => .failure 0 (ascii "Etc/GMT") (some (ascii "Etc/GMT")) (some UTC)

def observe (f : Form) : Nat → List Text → Observation
  | _,[] => .endOfList
  | n,s::ss =>
    if want f s = other f s then observe f (n+1) ss
    else .failure n s (want f s) (other f s)

inductive First (f : Form) : Nat → List Text → Observation → Prop
  | done : First f n [] .endOfList
  | next {s ss n o} : want f s = other f s → First f (n+1) ss o → First f n (s::ss) o
  | stop {s ss n} : want f s ≠ other f s → First f n (s::ss) (.failure n s (want f s) (other f s))

theorem first (f n ss) : First f n ss (observe f n ss) := by
  induction ss generalizing n with
  | nil => exact .done
  | cons s ss rest =>
    rw [observe]
    split
    · next yes => exact .next yes (rest _)
    · next no => exact .stop no

theorem mapping (s) (ok : select .identifier s table = some s) :
    select .identifier s table ≠ select .primary s table ↔ ∃ t,
      (⟨s,t⟩ : Zone) ∈ table ∧ s ≠ t := by
  obtain ⟨t,mem⟩ := isPresent ok
  constructor
  · intro diff
    exact ⟨t,mem,(different (s:=s) (cat:=projection) mem rfl).mp diff⟩
  · rintro ⟨v,hit,no⟩
    exact (different (s:=s) (cat:=projection) hit rfl).mpr no

end JsProof.Objects.Intl.NamedZone

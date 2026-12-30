import ObjectIntlInfoOrder

/-!
ECMA-402 (2026) §§10.2.3, 15.5.9–15.5.15. The input
data abstracts over implementation-defined lookups, after sorting
collations and zones as required. No particular CLDR release, set of
available locales, or default locale is selected here.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Info
open Values (Text)
open Options (ascii)

inductive Cycle where
  | h11 | h12 | h23 | h24
  deriving DecidableEq, Repr, Lean.ToExpr

def Cycle.code : Cycle → Text
  | .h11 => ascii "h11"
  | .h12 => ascii "h12"
  | .h23 => ascii "h23"
  | .h24 => ascii "h24"

inductive Day where
  | mon | tue | wed | thu | fri | sat | sun
  deriving DecidableEq, Repr, Lean.ToExpr

def Day.ordinal : Day → Nat
  | .mon => 1 | .tue => 2 | .wed => 3 | .thu => 4
  | .fri => 5 | .sat => 6 | .sun => 7

structure Week where
  firstDay : Day
  weekend : List Day
  bounded : weekend.length ≤ 7

/-- The collations list has already had its initial null removed.
The optional numbering system represents the first item at a matched
locale. Absence means the lookup returned undefined. -/
structure Data where
  calendars : Tag → List Text
  collations : Tag → List Text
  cycles : Tag → List Cycle
  numbering : Tag → Option Text
  zones : Text → List Text
  week : Tag → Week
  rtl : Tag → Option Bool
  noStandard : ∀ t x, x ∈ collations t → x ≠ ascii "standard" ∧ x ≠ ascii "search"
  collationOrder : ∀ t, Alphabetical (collations t)
  zoneOrder : ∀ region, Alphabetical (zones region)
  calendarsFit : ∀ t, (calendars t).length ≤ Arrays.maxLength
  collationsFit : ∀ t, (collations t).length ≤ Arrays.maxLength
  cyclesFit : ∀ t, (cycles t).length ≤ Arrays.maxLength
  zonesFit : ∀ region, (zones region).length ≤ Arrays.maxLength

def fallback (xs : List Text) (v : Text) := if xs.isEmpty then [v] else xs

def Data.calendar (d : Data) (t : Tag) := fallback (d.calendars t) (ascii "gregory")
def Data.hourCycle (d : Data) (t : Tag) :=
  fallback ((d.cycles t).map Cycle.code) (ascii "h23")
def Data.numeral (d : Data) (t : Tag) := [(d.numbering t).getD (ascii "latn")]
def Data.timeZones (d : Data) (t : Tag) := t.region.map d.zones

theorem more (xs : List Text) (v : Text) : 0 < (fallback xs v).length := by
  cases xs <;> exact Nat.succ_pos _

theorem fits {xs : List Text} (ok : xs.length ≤ Arrays.maxLength) (v : Text) :
    (fallback xs v).length ≤ Arrays.maxLength := by
  cases xs with
  | nil => exact (by decide : 1 ≤ Arrays.maxLength)
  | cons => exact ok

theorem cycles_only (d : Data) (t : Tag) (s : Text) (hit : s ∈ d.hourCycle t) :
    ∃ c : Cycle, c.code = s := by
  unfold Data.hourCycle fallback at hit
  split at hit
  · rw [List.mem_singleton] at hit
    exact ⟨.h23,hit.symm⟩
  · generalize d.cycles t = xs at hit
    induction xs with
    | nil => cases hit
    | cons x xs ih =>
      rw [List.map_cons,List.mem_cons] at hit
      rcases hit with eq|hit
      · exact ⟨x,eq.symm⟩
      · exact ih hit

end JsProof.Objects.Intl.Info

import ObjectIntlZoneClockFilter
import ObjectIntlZoneClockEqual
import ObjectIntlZoneClockTable
import ObjectIntlDateAccess
import ObjectDateCanonical
import ObjectIntlDateOffsetReject

/-!
Link every dictionary entry to the ISO Date input, options projection,
captured formatter and matching assertion. The two columns of a row are
read independently. The expected value never determines the ISO offset.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.ZoneClock
open Values (Text)
open Options (ascii)
open Temporal.ISO (zoneOffset)
open DatePrimitive (ops)

def short := Enumerate.spelling (ascii "short")
def options (name : Text) (pair : Bool) : Digits.Access.Entries :=
  ("timeZone",Enumerate.spelling name) ::
  (if pair then [("dateStyle",short)] else []) ++ [("timeStyle",short)]

def validate (ms n : Int) : Check → Bool
  | .same name => matchesZone name n
  | .parts _ h m => shows (shifted ms n) h m

def safe (ms : Int) (r : Row) :=
  (zoneOffset r.zone).any fun n => Dates.exact (shifted ms n) && validate ms n r.check

inductive Result (ms n : Int) (zone : Text) : Check → Prop where
  | pair : DateAccess.Visited (options zone true) → DateAccess.Visited (options name true) →
      Equal name n ms → Result ms n zone (.same name)
  | parts : DateAccess.Visited (options zone false) → Shown (shifted ms n) h m →
      Projected (shifted ms n) h m → Result ms n zone (.parts i h m)

def Valid (ms : Int) (r : Row) :=
  ∃ n, Local r.zone ms n ∧ Result ms n r.zone r.check

theorem checked {ms r} (ok : safe ms r = true) : Valid ms r := by
  rw [safe] at ok
  cases found : zoneOffset r.zone with
  | none => rw [found] at ok; cases ok
  | some n =>
    rw [found] at ok
    obtain ⟨bound,works⟩ := Bool.and_eq_true_iff.mp
      (show (Dates.exact (shifted ms n) && validate ms n r.check) = true from ok)
    refine ⟨n,numeric found bound,?_⟩
    cases e : r.check with
    | same name =>
      rw [e] at works
      exact .pair (DateAccess.visited _) (DateAccess.visited _) (equal works _)
    | parts i h m =>
      rw [e] at works
      exact .parts (DateAccess.visited _) (shown works) (projected works)

inductive Sequence (ms : Int) : List Row → Prop where
  | done : Sequence ms []
  | next : Valid ms r → Sequence ms tail → Sequence ms (r::tail)

theorem sequenceChecked {ms} {rs : List Row} (ok : rs.all (safe ms) = true) : Sequence ms rs := by
  induction rs with
  | nil => exact .done
  | cons r rs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact .next (checked ok.1) (ih ok.2)

structure Program where
  iso : Text
  rows : List Row
  deriving Repr, Lean.ToExpr

def correct (p : Program) :=
  !p.rows.isEmpty && legal p.rows &&
  match Dates.Canonical.parse p.iso with
  | some (.finite ms) => p.rows.all (safe ms)
  | _ => false

structure Passed (p : Program) : Prop where
  nonempty : p.rows.isEmpty = false
  entries : Traversed p.rows
  locale : Canonical.collectInput Canonical.Box.ops Filter.before (DateOffset.locale true) =
    some (.normal (DateOffset.tags true),DateOffset.after true)
  cached : ∀ proto fn h, DateAccess.Received proto fn h
  sequence : ∃ ms, Dates.Canonical.Parsed p.iso (.finite ms) ∧
    (∀ {slots : Slots} {i}, slots i Service.dateTime.name = true → ∀ codec proto,
      DateClip.single slots i (ops ms codec) proto DatePrimitive.heap (.object 0) =
        some (.normal (ms,none),DatePrimitive.heap)) ∧ Sequence ms p.rows

theorem passed {p} (ok : correct p = true) : Passed p := by
  rw [correct,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at ok
  obtain ⟨⟨someRows,good⟩,all⟩ := ok
  refine ⟨someRows,traversed good,DateOffset.collected true,DateAccess.received,?_⟩
  split at all
  next ms yes =>
    have parsed := Dates.Canonical.parsed yes
    exact ⟨ms,parsed,fun hit => DatePrimitive.single hit parsed.valid,sequenceChecked all⟩
  next => cases all

end JsProof.Objects.Intl.ZoneClock

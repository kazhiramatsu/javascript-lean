import ObjectIntlDateZoneFormat
import ObjectIntlDateZoneSize
import ObjectIntlDateZoneTable
import ObjectIntlDateOffsetReject
import ObjectIntlResultField

/-!
A successful numeric-zone branch stores the canonical ±HH:MM. Project resolvedOptions onto its ordinary timeZone data property independently of the selected locale, pattern and system clock.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DateZone
open Values (Text)
open Temporal.ISO (zoneOffset)
open Temporal.ZoneString (label)
open DateMirror (Numeric offset_iff)
open Options (ascii)

def valid (x : Entry) :=
  measured x.1 && Strings.allowed x.2 && decide (normalize x.1 = some x.2)

structure Answer (x : Entry) : Prop where
  localeList : Canonical.collectInput Canonical.Box.ops Filter.before .undef =
      some (.normal [],Filter.before)
  keys : DateMirror.Selected "timeZone" x.1 (Options.names .dateTime)
  minutes : ∃ n, Numeric x.1 n ∧ n.natAbs < 1440 ∧ label (some n) = x.2 ∧
      zoneOffset x.2 = some n
  output : ResultField.Fresh "timeZone" (some (Locales.text x.2))
  representable : Text.Representable x.2
  fixed : normalize x.2 = some x.2

theorem answer {x : Entry} (ok : valid x = true) : Answer x := by
  rw [valid,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,measured,Bool.and_eq_true] at ok
  refine ⟨DateOffset.collected false,DateMirror.selected ok.1.1.1 _ _ ⟨[],List.append_nil _⟩,
    ?_,ResultField.fresh _ _,Strings.allowed_iff.mp ok.1.2,stable ok.2⟩
  have norm := ok.2
  rw [normalize] at norm
  cases hit : zoneOffset x.1 with
  | none => rw [hit] at norm;cases norm
  | some n =>
    rw [hit] at norm
    have ok := offset_iff.mp hit
    have eq : label (some n) = x.2 := Option.some.inj norm
    exact ⟨n,ok,small ok,eq,eq ▸ roundtrip (small ok)⟩

def basic (s : Text) : Entry := (s,suffix s)

structure Short (s : Text) : Prop where
  length : Sized s
  result : Answer (basic s)

theorem short {s} (ok : valid (basic s) = true) : Short s := by
  have seen := answer ok
  rw [valid,Bool.and_eq_true,Bool.and_eq_true] at ok
  exact ⟨sized ok.1.1,seen⟩

end JsProof.Objects.Intl.DateZone

import ObjectIntlDateZoneFormat
import ObjectIntlDayPeriodClock
import ObjectIntlNumberSpanTemplate

/-!
ECMA-402 §§11.5.12–13, gregory. Compute the zone shift in nanoseconds,
then project hour and minute by Euclidean division. For the short English
h12 pattern, retain unknown separators and period names as parameters.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.ZoneClock
open Values (Text)
open Temporal.ZoneString (label two)
open Temporal.ISO (zoneOffset)
open NumberSpan (Item)
open Options (ascii)
open DayPeriod (hour12 spelled)

def adjusted (ms n : Int) : Int := ms * 1000000 + n * 60000000000
def shifted (ms n : Int) := adjusted ms n / 1000000

theorem localTime (ms n : Int) : shifted ms n = ms + n * 60000 := by
  have fact : adjusted ms n = (ms + n * 60000) * 1000000 := by
    rw [adjusted,Int.add_mul,Int.mul_assoc n]
    rfl
  rw [shifted,fact,Int.mul_ediv_cancel _ (by decide : (1000000:Int) ≠ 0)]

def hour (ms : Int) := (ms / 3600000 % 24).toNat
def minute (ms : Int) := (ms / 60000 % 60).toNat
def hourString (ms : Int) := spelled (hour12 (hour ms))
def minuteString (ms : Int) := two (minute ms)

def sequence (ms : Int) (colon space period : Text) : List Item :=
  [⟨ascii "hour",hourString ms,.shared⟩,⟨ascii "literal",colon,.shared⟩,
    ⟨ascii "minute",minuteString ms,.shared⟩,⟨ascii "literal",space,.shared⟩,
    ⟨ascii "dayPeriod",period,.shared⟩]

def project (parts : List Item) (kind : String) :=
  ((parts.filter (fun p => decide (p.kind = ascii kind))).head?).map Item.value

def shows (ms : Int) (h m : Text) := decide (hourString ms = h) && decide (minuteString ms = m)

structure Shown (ms : Int) (h m : Text) : Prop where
  hourBound : hour ms < 24
  minuteBound : minute ms < 60
  first : ∀ a b p, project (sequence ms a b p) "hour" = some h
  second : ∀ a b p, project (sequence ms a b p) "minute" = some m

theorem reduced (x : Int) (n : Nat) (large : 0 < n) : (x % n).toNat < n := by
  have hi := Int.emod_lt_of_pos x (Int.ofNat_lt.mpr large)
  have lo := Int.emod_nonneg x (Int.ne_of_gt (Int.ofNat_lt.mpr large))
  apply Int.ofNat_lt.mp
  rw [Int.toNat_of_nonneg lo]
  exact hi

theorem shown {ms h m} (ok : shows ms h m = true) : Shown ms h m := by
  rw [shows,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at ok
  have rh := ok.1
  have rm := ok.2
  subst h m
  exact ⟨reduced _ _ (by decide),reduced _ _ (by decide),fun _ _ _ => rfl,fun _ _ _ => rfl⟩

structure Local (z : Text) (ms n : Int) : Prop where
  read : DateMirror.Numeric z n
  canonical : zoneOffset (label (some n)) = some n
  instant : shifted ms n = ms + n * 60000
  exact : Dates.exact (shifted ms n) = true

theorem numeric {z n ms} (read : zoneOffset z = some n)
    (safe : Dates.exact (shifted ms n) = true) : Local z ms n :=
  let r := DateMirror.offset_iff.mp read
  ⟨r,DateZone.roundtrip (DateZone.small r),localTime ..,safe⟩

end JsProof.Objects.Intl.ZoneClock

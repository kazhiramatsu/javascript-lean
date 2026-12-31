import ObjectDateDisplay
import ObjectDateRead
import Test262DatePeerCopyRealm
import Test262CompoundArithmetic
import Test262Assert

/-! The UTC date fixes the civil fields. Each realm can supply its own
implementation-defined zone spelling. No reference spelling is assumed. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.DateDefaultRows
open Objects Objects.Dates
open Values (Number Datum Text)
open GeneratorMeta (V key num ascii)
open DatePeerCopy (Origin initial)
open Conversion (toStringKey valueOfKey)
open Conversion.Exotic (argument Converts)

def input := Input.fields {year:=2010,month:=1,day:=1}
def millis : Int := 1264982400000
def instant := Epoch.finite millis
def civil : Display.Fields :=
  ⟨ascii "Mon",ascii "Feb",ascii "01",ascii "2010",ascii "00:00:00 GMT"⟩
def shown (zone : Option Text) := Display.spell civil zone .full

theorem stamp : Construct input instant ∧ instant.Valid :=
  construct (x:=input) (e:=instant) rfl

theorem view : Display.fields millis = some civil := by rfl

structure Host where
  zone : Option Text
  pair : Strings.allowed (shown zone ++ shown zone) = true

def Host.ds (h : Host) := shown h.zone
def Host.text (h : Host) : V := .primitive (.text h.ds)

theorem Host.single (h : Host) : Strings.allowed h.ds = true := by
  have ok : Strings.allowed (h.ds ++ h.ds) = true := h.pair
  rw [Strings.allowed,List.all_append,List.length_append] at ok
  obtain ⟨yes,len⟩ := Bool.and_eq_true_iff.mp ok
  exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp yes).1,
    decide_eq_true (Nat.le_trans (Nat.le_add_right _ _) (of_decide_eq_true len))⟩

theorem Host.suffix (h : Host) (n : Nat) (small : n < 10) :
    Strings.allowed (h.ds ++ [48+n]) = true := by
  have ok : Strings.allowed (h.ds ++ h.ds) = true := h.pair
  rw [Strings.allowed,List.all_append,List.length_append] at ok
  obtain ⟨yes,len⟩ := Bool.and_eq_true_iff.mp ok
  rw [Strings.allowed,List.all_append,List.length_append]
  have one : 1 ≤ h.ds.length := Nat.succ_le_succ (Nat.zero_le _)
  have digit : 48 + n < 65536 := Nat.lt_trans (Nat.add_lt_add_left small 48) (by decide)
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨(Bool.and_eq_true_iff.mp yes).1,Bool.and_eq_true_iff.mpr ⟨decide_eq_true digit,rfl⟩⟩,decide_eq_true (Nat.le_trans
        (Nat.add_le_add_left one _) (of_decide_eq_true len))⟩

theorem rendered (h : Host) :
    Display.render .full h.zone instant = some h.ds := by
  rw [instant,Display.render,view]
  dsimp only [Option.bind]
  change (if Strings.allowed h.ds then some h.ds else none) = _
  rw [ite_eq_left h.single]

theorem enough (h : Host) :
    Text.Representable (h.ds ++ h.ds) ∧
    (∀ n : Nat, n < 10 → Text.Representable (h.ds ++ [48+n])) :=
  ⟨Strings.allowed_iff.mp h.pair,fun n lt => Strings.allowed_iff.mp (h.suffix n lt)⟩

theorem realizable : ∃ h : Host, h.zone = none := by
  exact ⟨⟨none,rfl⟩,rfl⟩

theorem same (d : Datum) : Harness.Returns (some true) d d :=
  .sameValue ((Harness.same_iff _ _).mpr rfl)

end JsProof.Test262.DateDefaultRows

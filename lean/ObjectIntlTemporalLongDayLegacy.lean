import ObjectIntlDateString
import ObjectIntlTemporalWeekdayValue
import ObjectTemporalStrings
import Test262Reflexivity

/-!
Date.parse (ECMA-262 §21.4.3.2) treats an unzoned date-time as
local. We model the exact zero-offset case, checking that the input
is a seconds-precision Date Time String Format spelling before using
the existing terminal-Z parser and TimeClip. This does not equate
the two date syntaxes for an arbitrary host time zone.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.TemporalLongDay
open Options (ascii)
open Temporal (Date Time Payload)
open Temporal.Rounding (Civil)
open Values (Text)

def day : Date := ⟨1976,11,18⟩
def localTime : Time := ⟨15,23,30,0,0,0⟩
def offsetTime : Time := {localTime with hour:=14}
def plain := ascii "1976-11-18T15:23:30"
def instant := ascii "1976-11-18T14:23:30Z"
def reference : Civil := ⟨day,localTime⟩
def ms := reference.epoch / 1000000

def localMillis (localOffset : Int) (c : Civil) :=
  c.epoch / 1000000 - localOffset

structure Legacy (hostOffset : Int) (source : Text) (stamp : Int) : Prop where
  canonical : source = Temporal.Render.combined .second reference
  parsed : Temporal.ISO.Parsed .dateTime source ⟨.dateTime day localTime,.utc⟩
  adjusts : localMillis hostOffset reference = stamp
  whole : reference.epoch = (stamp + hostOffset)*1000000
  clipped : Dates.Epoch.clip stamp = .finite stamp

theorem interpreted : Legacy 0 plain ms := by
  refine ⟨by kernel_rfl,Temporal.ISO.parsed ?_,by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
  kernel_rfl

theorem canonical : Dates.Canonical.Parsed (plain ++ [90]) (.finite ms) := by
  apply Dates.Canonical.parsed
  kernel_rfl

theorem hostRequired {offset} (ok : Legacy offset plain ms) : offset = 0 := by
  have h : ms - offset = ms := ok.adjusts
  have e : -offset = 0 := Int.add_left_cancel (a:=ms) (h.trans (Int.add_zero ms).symm)
  rw [← Int.neg_neg offset,e,Int.neg_zero]

theorem allocated (w : Dates.World Unit) (proto : ObjectId) :
    let i := w.heap.nodes.length
    let t := DateString.fresh w proto (.finite ms)
    w.heap.node i = none ∧ t.heap.node i = some {prototype:=some proto} ∧
    t.internal i = some (.finite ms) ∧ w.extendsHeap t :=
  let h := DateString.allocated w proto (.finite ms)
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩

end JsProof.Objects.Intl.TemporalLongDay

import Test262TemporalEpoch
import Test262TemporalAccessorGet
import ObjectTemporalRenderISO

/-!
A single view supplies the constructor slots, day and clock used by
getters and methods. ISO spelling is checked against a second parse of the
local date and clock, followed by recovery of the original instant.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDisplay
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm)
open TemporalRound (Point)
open GeneratorMeta (key V ascii)
open Rounding (Civil)
open Projection (Scalar)
open Objects.Temporal.Epoch (wall Local)

inductive Source where
  | instant (epoch : Int)
  | zoned (epoch : Int) (zone : Text)
  deriving Lean.ToExpr

def Source.input : Source → Input
  | .instant n => ⟨.instant,[.big n]⟩
  | .zoned n zone => ⟨.zonedDateTime,[.big n,.text zone]⟩

def Source.epoch : Source → Int
  | .instant n | .zoned n _ => n

def Source.suffix : Source → Text
  | .instant _ => [90]
  | .zoned _ zone =>
    let label := if zone = ascii "-00:00" then ascii "+00:00" else zone
    let offset := if zone = ascii "UTC" then ascii "+00:00" else label
    offset ++ [91] ++ label ++ [93]

def Source.slot : Source → Payload
  | .instant n => .instant n
  | .zoned n _ => .zonedUTC n

structure View where
  point : Point
  civil : Civil
  deriving Lean.ToExpr

def view (x : Source) : Option View := do
  let a ← TemporalRound.prepare x.input
  guard (decide (x.slot = a.payload))
  let c ← wall x.epoch a.offset
  return ⟨a,c⟩

structure Resolved (x : Source) (v : View) : Prop where
  converted : TemporalRound.Converted x.input v.point
  slot : x.slot = v.point.payload
  clock : Local x.epoch v.point.offset v.civil

theorem resolved {x v} (ok : view x = some v) : Resolved x v := by
  obtain ⟨_,arg,ok⟩ := Exact.next ok
  obtain ⟨_,h,ok⟩ := Exact.next ok
  obtain ⟨_,date,ok⟩ := Exact.next ok
  cases ok
  exact ⟨TemporalRound.converted arg,of_decide_eq_true (GeneratorMeta.guarded h),Epoch.local_time date⟩

def render (x : Source) (v : View) : Text :=
  Render.combined .auto v.civil ++ x.suffix

def printed (x : Source) (v : View) (s : Text) : Bool :=
  decide (render x v = s) &&
  Render.checkISO .auto (.dateTime v.civil.date v.civil.time) (Render.combined .auto v.civil)

structure Printed (x : Source) (v : View) (s : Text) : Prop where
  format : s = Render.combined .auto v.civil ++ x.suffix
  clock : Render.Encoded .auto (.dateTime v.civil.date v.civil.time) (Render.combined .auto v.civil)
  instant : v.civil.date.utc v.civil.time - v.point.offset = x.epoch

theorem printed_iso {x v s} (cv : Resolved x v) (ok : printed x v s = true) : Printed x v s := by
  obtain ⟨format,clock⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨(of_decide_eq_true format).symm,Render.checkedISO clock,cv.clock.recover⟩

end JsProof.Test262.TemporalDisplay

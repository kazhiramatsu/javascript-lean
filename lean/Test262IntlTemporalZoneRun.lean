import Test262IntlTemporalZoneRead
import ObjectIntlTemporalZoneReads

/-!
Per-point obligations cover fresh constructor results, the civil clock
projection and the observable records on both output paths. A successful
comparison must consume every parsed assertion and every scheduled call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTemporalZone
open Values (Text Number)
open Objects


open Intl.TemporalZone
open Intl.DatePlain (Shape)
open Intl.Options (ascii)
open Intl.NumberSpan (Item Origin)
open IntlTemporalEra (Form)

open Intl.TemporalStyle (calendar partialCalendar)

structure Ready (s : Shape) (b : Bool) : Prop where
  literal : ∀ x ∈ args s b, x.Exact
  calendarArg : selectedCalendar s b = some (calendar s) ∧
    Temporal.CalendarId.known (calendar s) = true ∧
    (partialCalendar s = true → calendar s = ascii "gregory")
  validSlot : (input s b).Valid (value s b)
  creates : Built s b
  fromSlot : Intl.TemporalOverlap.wall (value s b) = some (civil s b)
  unchanged : ∀ zone, Intl.TemporalWall.adjust zone true (ns s b) = ns s b ∧
    ns s b / 1000000 = Intl.DatePrimitive.millis (civil s b) ∧
    ns s b % 1000000 = Int.ofNat ((time s b).microsecond*1000+(time s b).nanosecond)

theorem ready (s b) : Ready s b :=
  ⟨exactArgs s b,calendarValid s b,valid s b,built s b,(slots s b).2.2,fun z => clock z s b⟩

def actual (m : Form) (g : Gaps) (p : Point) :=
  let ps := rows g m.range p
  if m.parts then Expected.parts ps else Expected.text (Intl.TemporalWall.render ps)

def Expected.evaluate (g : Gaps) : Expected → Expected
  | .text t => .text (fill g t)
  | .parts ps => .parts (ps.map (subst g))

structure Compared (m : Form) (g : Gaps) (p : Point) (e : Expected) : Prop where
  left : Ready p.shape p.second
  right : m.range = true → Ready p.shape true ∧ ns p.shape false < ns p.shape true
  heap : m.parts = true → Readable m.range (rows g m.range p)
  equal : e.evaluate (selectedGaps g m.range) = actual m g p

theorem compared (m g p) : Compared m g p (actual m codes p) := by
  refine ⟨ready _ _,fun _ => ⟨ready _ _,increasing p.shape⟩,fun _ => component g m.range p,?_⟩
  rcases m with ⟨r,h⟩
  cases h
  · exact congrArg Expected.text (outputs g r p)
  · exact congrArg Expected.parts (records g r p)

inductive Trace (m : Form) (g : Gaps) : List Point → List Expected → Prop
  | nil : Trace m g [] []
  | step {p ps x xs} : Compared m g p x → Trace m g ps xs → Trace m g (p::ps) (x::xs)

theorem trace (m g ps) : Trace m g ps (ps.map (actual m codes)) := by
  induction ps with
  | nil => exact .nil
  | cons p ps rest => exact .step (compared m g p) rest

end JsProof.Test262.IntlTemporalZone

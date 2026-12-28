import Test262TemporalRecordInvoke

/-!
The branch testing dotted capital I writes a new string into the same
writable data property. The object is fresh relative to the start of
this iteration, so the changed heap still preserves every older slot.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.TemporalRecord
open Objects Objects.Temporal
open TemporalInvalid (Site Realm Fixture Attempt Operand Shared Ready)
open TemporalTypes (Part Bag Global TypeErrorInfo Clean Stored)
open TemporalWrong (Printable)
open TemporalText (Bound Expect)
open GeneratorMeta (V key ascii)
open Values (Text Datum)

variable {S : Type} {w u z : World S} {r : Realm} {e : TypeErrorInfo}
  {s : Site} {i j fn : ObjectId} {f : Family} {xs : Bag} {id : Text} {val : ISO.Reading}
variable {a : Attempt} {b : Option Fixture} {item : Operand} {p : Payload}
open TemporalTypes (Made Seen build)
open TemporalInfinity (Along Sequence)
variable {v : World S} {next : Text}

def Changed (j : ObjectId) (next : Text) (u z : World S) :=
  (∀ call, Objects.Set call u.heap j Part.calendar.key (.primitive (.text next))
    (.object j) 1 (.normal true,z.heap)) ∧
  z.internal = u.internal ∧ z.symbol = u.symbol

theorem alter (fresh : w.heap.node j = none) (ext : w.extendsHeap u)
    (slot : Stored r (withCalendar id xs) j u) (next : Text) :
    ∃ z, Changed j next u z ∧ w.extendsHeap z ∧
      Stored r (withCalendar next (withCalendar id xs)) j z := by
  let replacement := build r (withCalendar next (withCalendar id xs))
  let z := {u with heap := u.heap.setNode j replacement}
  have own := Object.own_put (build r xs) Part.calendar.key (TemporalTypes.Atom.text id).data
  refine ⟨z,⟨?_,rfl,rfl⟩,⟨ext.1,?_⟩,Heap.node_setNode slot.1 replacement,slot.2⟩
  · intro call
    exact ⟨_,Search.own slot.1 own,.data (.replace slot.1 own)⟩
  · intro k o hit
    have ne : k ≠ j := by intro eq;rw [eq,fresh] at hit;cases hit
    obtain ⟨same,inner⟩ := ext.2 k o hit
    exact ⟨(Heap.node_setNode_other u.heap ne replacement).trans same,inner⟩

structure Change where
  text : Text
  checks : List Attempt
  deriving Lean.ToExpr

def Change.check (s : Site) (b : Option Fixture) (c : Change) :=
  !CalendarId.mayResolve true c.text && !c.checks.isEmpty &&
    c.checks.all (TemporalCalendar.legal s b)

def Reject (strict : Bool) (r : Realm) (e : TypeErrorInfo) (s : Site) (b : Option Fixture)
    (i j : ObjectId) (next : Text) (a : Attempt) (w z : World S) :=
  TemporalBuiltin.Resolved strict w.heap r.root r.fn s.target ∧ r.calls r.fn = true ∧
    ∃ u, Entry r s b w i j a u ∧ u.internal j = none ∧
      Seen u j .calendar (some (.text next)) ∧
      (∀ env : CalendarId.Host, ¬ CalendarId.Accepts env true next) ∧
      TemporalTypes.Caught r e u z .range

def Retest (strict : Bool) (r : Realm) (e : TypeErrorInfo) (s : Site) (b : Option Fixture)
    (i j : ObjectId) (u z : World S) : Option Change → Prop
  | none => u = z
  | some c => ∃ y, Changed j c.text u y ∧
      Sequence (Reject strict r e s b i j c.text) c.checks y z

theorem retest (strict : Bool) (live : Global r e s w) (ctx : Bound r w s b i)
    (clean : Clean r w) (fresh : w.heap.node j = none) (ext : w.extendsHeap u)
    (slot : Stored r (withCalendar id xs) j u) (change : Option Change)
    (ok : change.all (Change.check s b) = true) :
    ∃ z, Retest strict r e s b i j u z change ∧ w.extendsHeap z := by
  cases change with
  | none => exact ⟨u,rfl,ext⟩
  | some c =>
    change Change.check s b c = true at ok
    rw [Change.check,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at ok
    obtain ⟨y,written,wy,store⟩ := alter fresh ext slot c.text
    have each : Along (Reject strict r e s b i j c.text) c.checks y := by
      intro a mem m ym
      have wm := World.append wy ym
      have here := live.preserved wm
      have legal := (Values.checked_all _ _).mp ok.2 a mem
      obtain ⟨t,inv,mt⟩ := enter j here (ctx.preserved wm) legal
      have data := store.preserved (World.append ym mt)
      obtain ⟨z,threw,tz⟩ := TemporalTypes.caught (here.preserved mt) .range
      exact ⟨z,⟨here.site.resolved strict,here.site.callable,t,inv,data.2,
        data.read (clean.preserved (World.append wm mt)) .calendar,
        CalendarId.denied ok.1.1,threw⟩,World.append mt tz⟩
    obtain ⟨z,run,yz⟩ := TemporalInfinity.sequenceAt each 0
    exact ⟨z,⟨y,written,run⟩,World.append wy yz⟩

end JsProof.Test262.TemporalRecord

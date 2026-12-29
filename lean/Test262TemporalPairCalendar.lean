import Test262TemporalPairMarked
import ObjectTemporalCalendarId

/-!
The withCalendar call uses the mandatory ISO identifier. Method
lookup and entry precede allocation. The date or instant payload is
unchanged and the new object receives its own ISO annotation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPair
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Calendars At)
open TemporalBoundary (Span)
open TemporalDay (Extension same grow Initialized)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)
open Values (Text)

open TemporalMove (Context Statement Store State names Scope)
open TemporalMatrix (Ready Entry)
open TemporalBoundary (num)
open GeneratorMeta (ascii)
open TemporalDistance (Host Live Call)
open TopLevel (Env)
open TemporalDay (bound Pending)
open TemporalBoundary (Start)


open TemporalBuiltin (ValueSlot)

def isoArg : List V := [.primitive (.text (ascii "iso8601"))]

theorem identifier (env : CalendarId.Host) :
    CalendarId.Accepts env true (ascii "iso8601") ∧
    (ascii "iso8601").map ISO.lowerASCII = ISO.isoId := by
  exact ⟨⟨_,.bare rfl rfl,env.mandatory⟩,rfl⟩

structure WithISO (strict : Bool) (r : Host) (c : Context) (v : DateValue)
    (i : ObjectId) (w : World S) (a : Calendars) (j : ObjectId) (t : World S)
    (b : Calendars) : Prop where
  input : At r.host c.p v w a i
  method : ∃ fn,
    (∀ call, Get call w.heap i (key "withCalendar") (.object i) 2
      (.normal (.object fn),w.heap)) ∧
    TemporalBuiltin.Resolved strict w.heap r.root fn
      (.method c.p.kind.family.name true "withCalendar") ∧ r.calls fn = true
  entry : ∀ next : ObjectId → List V → Heap S → Option (Objects.Outcome S Unit),
    enter w.slots (.require c.p.kind.family) (.object i) isoArg w.heap next =
      next i isoArg w.heap
  mandatory : ∀ env : CalendarId.Host, CalendarId.Accepts env true (ascii "iso8601") ∧
    (ascii "iso8601").map ISO.lowerASCII = ISO.isoId
  output : FreshCopy r c v none w a j t b
  fresh : i ≠ j
  preserved : t.internal j = w.internal i

variable {S : Type} {r : Host} {c : Context} {st : Store} {e f : Env} {w t u m : World S}
  {a b l : Calendars} {i j id : ObjectId} {v z : DateValue} {x : Sample} {q : Row}
  {strict : Bool} {p : Program}

variable {s : Slot} {target : Object} {unit : Text} {g : Env}

theorem withISO (strict : Bool) (full : Full r c.p w) (kind : c.p.kind ≠ .yearMonth)
    (orig : At r.host c.p v w a i) (ok : Shift.Valid c.p.system c.p.kind v) :
    ∃ j t b, WithISO strict r c v i w a j t b ∧ Growth w a t b := by
  obtain ⟨fn,_,_,prop,call,_⟩ := full.extra kind
  have site := full.ready.live.before.fields.live.global.site
  have resolved := TemporalBuiltin.resolved strict (.member site.first site.second prop)
  obtain ⟨j,t,b,copy,ex⟩ := allocate (c := c) r w a none ok
  refine ⟨j,t,b,⟨orig,⟨fn,?_,resolved,call⟩,orig.enter _,identifier,
    copy,orig.fresh copy.allocated.2.1,copy.held.slot.trans orig.slot.symm⟩,ex⟩
  intro f
  obtain ⟨o,node,own⟩ := prop
  exact ⟨_,Search.parent orig.node rfl rfl (.own node own),Objects.Read.data⟩

end JsProof.Test262.TemporalPair

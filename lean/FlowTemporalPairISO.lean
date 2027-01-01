import FlowTemporalPairRows

/-!
withCalendar produces a fresh copy with the same internal value
and an ISO calendar marker. Method resolution and the receiver gate
are checked before the new date is created.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPairComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key ascii)
open TemporalMerge (Params Calendars At)
open TemporalMove (Context Store)
open TemporalDistance (Host Call)
open TopLevel (Env)
open TemporalDense
open Values (Text)
variable {S : Type} {w t u m : World S} {a b l : Calendars}
  {i j : ObjectId} {v z : DateValue} {d : Shift.Amount} {r : Host} {strict opt : Bool} {c : Context}
  {e f g : Env} {msg : Text} {target : Object}
open TemporalMatrix (Entry)
open TemporalPair (Sample Row Slot)
variable {x y : Sample} {q : Row} {s : Slot} {p : TemporalPair.Program}
  {outer : Env} {tag : Option Civil.System} {week first ym : Bool}
  {n k id : ObjectId} {vs : List V} {ks : List Key}

open TemporalPair (FreshCopy Marked WithISO mark isoArg)

def copy (r : Host) (c : Context) (v : DateValue) (tag : Option Civil.System)
    (j : ObjectId) : Plan S :=
  seq (expect (TemporalFields.create r.prototype (v.payload c.p.kind)) j) <|
    after (update fun w a => (w,mark a j tag)) fun t b => Marked r c v tag t b j

theorem copy_iff :
    Pass (copy r c v tag j) w a t b ↔ FreshCopy r c v tag w a j t b := by
  rw [copy,seq_iff]
  constructor
  · rintro ⟨m,h,ran,rest⟩
    obtain ⟨alloc,rfl⟩ := expect_iff.mp ran
    obtain ⟨made,fresh⟩ := TemporalFields.create_iff.mp alloc
    obtain ⟨step,held⟩ := after_iff.mp rest
    have pair := update_iff.mp step
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
    exact ⟨made,fresh,rfl,held⟩
  · rintro ⟨made,fresh,rfl,held⟩
    exact ⟨t,_,expect_iff.mpr ⟨TemporalFields.create_iff.mpr ⟨made,fresh⟩,rfl⟩,
      after_iff.mpr ⟨update_iff.mpr rfl,held⟩⟩

def withISO (strict : Bool) (r : Host) (c : Context) (v : DateValue) (i j : ObjectId) : Plan S :=
  capture fun w a =>
    before (fun _ _ => At r.host c.p v w a i) <|
    choose fun fn =>
    probe i (key "withCalendar") (.object fn) <|
    resolve strict r.root fn (.method c.p.kind.family.name true "withCalendar") <|
    before (fun _ _ => r.calls fn = true) <|
    before (fun _ _ => ∀ cont : ObjectId → List V → Heap S → Option (Objects.Outcome S Unit),
      enter w.slots (.require c.p.kind.family) (.object i) isoArg w.heap cont =
        cont i isoArg w.heap) <|
    before (fun _ _ => ∀ env : CalendarId.Host, CalendarId.Accepts env true (ascii "iso8601") ∧
      (ascii "iso8601").map ISO.lowerASCII = ISO.isoId) <|
    after (copy r c v none j) fun t _ => i ≠ j ∧ t.internal j = w.internal i

theorem withISO_iff :
    Pass (withISO strict r c v i j) w a t b ↔ WithISO strict r c v i w a j t b := by
  rw [withISO,capture_iff,before_iff,choose_iff]
  constructor
  · rintro ⟨source,fn,steps⟩
    rw [probe_iff,resolve_iff,before_iff,before_iff,before_iff,after_iff,copy_iff] at steps
    obtain ⟨own,method,callable,entered,mandatory,out,fresh,same⟩ := steps
    exact ⟨source,⟨fn,own,method,callable⟩,entered,mandatory,out,fresh,same⟩
  · rintro ⟨source,⟨fn,own,method,callable⟩,entered,mandatory,out,fresh,same⟩
    refine ⟨source,fn,?_⟩
    rw [probe_iff,resolve_iff,before_iff,before_iff,before_iff,after_iff,copy_iff]
    exact ⟨own,method,callable,entered,mandatory,out,fresh,same⟩

theorem copy_identity (h : Pass (withISO strict r c v i j) w a t b) :
    j = w.heap.nodes.length ∧ j ≠ i ∧ t.internal j = w.internal i ∧ b j = none := by
  have done := withISO_iff.mp h
  exact ⟨creation_id done.output.create,Ne.symm done.fresh,done.preserved,done.output.held.calendar⟩

end JsProof.Test262.TemporalPairComposition

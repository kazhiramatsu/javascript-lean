import Test262TemporalRejectHelperSource

/-!
Malformed input fails before GetTemporalOverflowOption. A
well-formed short ISO date outside the year-month interval reaches
the own overflow data property first. The options object exists
before either branch and the thrown object is freshly allocated.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRejectHelper
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Site Fixture Row Attempt Live Ready Caught Shared Loaded)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open TemporalLex (Reader take word arrow family string)
open TemporalRejectStrings (Bound)
open TemporalInvalid (Unpack)

theorem fails {x k} (h : phase x = some k) : RejectStrings.fails .yearMonth x = true := by
  change (!(match RejectStrings.shape .yearMonth x with
    | some (c,a) => RejectStrings.within .yearMonth c.parts a &&
        (!RejectStrings.needsCalendar .yearMonth || RejectStrings.calendar CalendarId.all.has c a)
    | none => false)) = true
  unfold phase at h
  cases hit : RejectStrings.shape .yearMonth x with
  | none => rfl
  | some fields =>
    obtain ⟨c,a⟩ := fields
    rw [hit] at h
    change (if c.shortForm then
      if (a.calendar.getD ISO.isoId).map ISO.lowerASCII != ISO.isoId then some Phase.syntax
      else if !RejectStrings.within .yearMonth c.parts a then some Phase.bounds
      else none
      else none) = some k at h
    change (!(RejectStrings.within .yearMonth c.parts a &&
      (if c.shortForm then (a.calendar.getD ISO.isoId).map ISO.lowerASCII == ISO.isoId
      else CalendarId.all.has ((a.calendar.getD ISO.isoId).map ISO.lowerASCII)))) = true
    cases eq : c.shortForm <;> rw [eq] at h
    · cases h
    · change (if !((a.calendar.getD ISO.isoId).map ISO.lowerASCII == ISO.isoId) then some Phase.syntax
        else if !RejectStrings.within .yearMonth c.parts a then some Phase.bounds
        else none) = some k at h
      cases same : ((a.calendar.getD ISO.isoId).map ISO.lowerASCII == ISO.isoId)
      · cases RejectStrings.within .yearMonth c.parts a <;> rfl
      · rw [same] at h
        cases b : RejectStrings.within .yearMonth c.parts a
        · rfl
        · rw [b] at h; cases h

def overflow (r : Realm) (mode : Text) : Object :=
  TemporalBrand.record r.toRealm "overflow" (.text mode) none

variable {S : Type} {r : Realm} {w : World S} {x : Text} {k : Phase}

def Gets (r : Realm) (w : World S) (mode : Text) (trace : List Text) :=
  let i := w.heap.nodes.length
  let t := w.push (overflow r mode) none
  trace = [] ∨
    (trace = [mode] ∧ ∀ call, Get call t.heap i (key "overflow") (.object i) 1
      (.normal (.primitive (.text mode)),t.heap))

def requests (k : Phase) (mode : Text) : List Text :=
  match k with
  | .syntax => []
  | .bounds => [mode]

theorem gets (r : Realm) (w : World S) (mode : Text) (k : Phase) :
    Gets r w mode (requests k mode) := by
  cases k with
  | «syntax» => exact Or.inl rfl
  | bounds =>
    obtain ⟨_,node,_,_⟩ := World.push_state w (overflow r mode) none
    exact .inr ⟨rfl,fun _ => ⟨_,Search.own node (Object.own_put _ _ _),Objects.Read.data⟩⟩

structure Call (strict : Bool) (r : Realm) (x : Text) (k : Phase) (mode : Text)
    (w t : World S) : Prop where
  resolved : TemporalBuiltin.Resolved strict w.heap r.root r.fn yearSite.target
  callable : r.calls r.fn = true
  kind : phase x = some k
  reads : Gets r w mode (requests k mode)
  result : TemporalRejectStrings.Thrown r .yearMonth x (w.push (overflow r mode) none) t

theorem call (strict : Bool) (mode : Text) (live : Live r yearSite w) (ok : phase x = some k) :
    ∃ t, Call strict r x k mode w t ∧ w.extendsHeap t := by
  have keep := (World.push_state w (overflow r mode) none).2.2.2
  obtain ⟨t,bad,later⟩ := TemporalRejectStrings.throws (live.preserved keep) (fails ok)
  exact ⟨t,⟨live.resolved strict,live.callable,ok,gets _ _ _ _,bad⟩,World.append keep later⟩

end JsProof.Test262.TemporalRejectHelper

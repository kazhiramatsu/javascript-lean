import ObjectIntlTemporalWeekdayFilter

/-!
The English weekday profile depends only on the weekday and day
projections. Other parts may vary. The callback and substring proofs
are derived for all admissible arrays, independent of punctuation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.TemporalWeekday
open NumberSpan (Item)
open Options (ascii)
open Intl.TemporalWall (render heap included)
open TemporalLimit (Scanned looked inString)
open Values (Text)

def wd := ascii "weekday"
def dd := ascii "day"

def endpoints (pair high : Bool) := if pair then [false,true] else [high]

structure Layout (pair short high : Bool) (ps : List Item) : Prop where
  fits : ps.length ≤ Arrays.maxLength
  days : values dd ps = (endpoints pair high).map day
  names : values wd ps = (endpoints pair high).map (spelling short)

def records (short high : Bool) (o : NumberSpan.Origin) : List Item :=
  [⟨dd,day high,o⟩,⟨wd,spelling short high,o⟩]

theorem possible (pair short high) : ∃ ps, Layout pair short high ps := by
  cases pair with
  | false => exact ⟨records short high .shared,by exact (by decide : 2 ≤ Arrays.maxLength),rfl,rfl⟩
  | true => exact ⟨records short false .start ++ records short true .finish,
      by exact (by decide : 4 ≤ Arrays.maxLength),rfl,rfl⟩

theorem contains {name q : Text} {ps} (hit : q ∈ values name ps) :
    included (render ps) q = .flag true := by
  have found : ∀ {ps : List Item} (left : Text), q ∈ values name ps →
      included (left ++ render ps) q = .flag true := by
    intro xs
    induction xs with
    | nil => intro _ h; cases h
    | cons p xs ih =>
      intro left h
      rw [render,← List.append_assoc]
      rw [values] at h
      cases ok : selected name p with
      | false =>
        rw [ok,ite_eq_right (by decide : false ≠ true)] at h
        exact ih _ h
      | true =>
        rw [ok,ite_eq_left rfl] at h
        cases h with
        | head => exact TemporalWall.inside _ _ _
        | tail _ more => exact ih _ more
  exact found [] hit

def Found (ps : List Item) (name text : Text) :=
  Scanned (heap false ps) (key name) 0 ps (some text)

theorem single {short high ps} (data : Layout false short high ps) :
    Found ps wd (spelling short high) ∧ Found ps dd (day high) := by
  have a := looked (key wd) data.fits
  have b := looked (key dd) data.fits
  rw [firstField,data.names] at a
  rw [firstField,data.days] at b
  exact ⟨a,b⟩

def output (pair high : Bool) := if pair then false else high

structure StringRun (pair short high : Bool) (ps : List Item) : Prop where
  first : ∃ i, Stops (succeeds (render ps)) (names short) i
  eachDay : ∀ k ∈ endpoints pair high, included (render ps) (day k) = .flag true

theorem allStrings {pair short high ps} (data : Layout pair short high ps) :
    StringRun pair short high ps := by
  constructor
  · apply someWeekday (high:=output pair high)
    apply contains (name:=wd)
    rw [data.names]
    cases pair <;> exact .head _
  · intro k present
    apply contains (name:=dd)
    rw [data.days]
    cases pair with
    | false =>
      cases present with
      | head => exact .head _
      | tail _ no => cases no
    | true =>
      cases present with
      | head => exact .head _
      | tail _ more =>
        cases more with
        | head => exact .tail _ (.head _)
        | tail _ absurd => cases absurd

structure IntervalRun (ps : List Item) : Prop where
  byName : Filtered ps wd [spelling false false, spelling false true]
  byDay : Filtered ps dd [day false, day true]
  namesLength : 0 < [spelling false false, spelling false true].length
  daysLength : 2 ≤ [day false, day true].length
  each : ∀ k, Stops (equals (spelling false k)) (names false) (position k)
  lower : Stops (equals (ascii "19")) [day false,day true] 0
  upper : Stops (equals (ascii "13")) [day false,day true] 1

theorem interval {ps} (data : Layout true false false ps) : IntervalRun ps :=
  ⟨filtered data.fits data.names,filtered data.fits data.days,by decide,by decide,
    index false,days.1,days.2⟩

end JsProof.Objects.Intl.TemporalWeekday

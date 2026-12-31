import ObjectIntlClockAliasSpread

/-!
TimeClip and rendering of the actual numeric argument 0. Keep the
canonical zone of the underlying clock separate from the preserved
option identifier. Formatting requires equal layouts for the same
zone and epoch. Neither the clock text nor its punctuation is fixed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.ClockAlias
open Values (Text)
open Options (ascii field)
open Catalogue (Zone Zones)
open NamedZone (Edition select)

open Locales (text)

set_option exponentiation.threshold 4096

def zero := Values.Number.ofNat 0
theorem epoch {slots : Slots} {owner : ObjectId} {S} (h : Heap S)
    (brand : slots owner Service.dateTime.name = true) (codec : Strings.Ops S)
    (proto : ObjectId) :
    DateClip.run slots owner codec proto h zero none false = some (.normal (0,none),h) := by
  rw [DateClip.execute brand];rfl

def offset := (330 : Int) * 60000
def localDay : Dates.Parts := {year:=1970,month:=0,hour:=5,minute:=30}
theorem shifted : Intl.DatePrimitive.millis localDay = 0+offset := by kernel_rfl

def display (render : Text → Int → Text) (old side) :=
  render (slot old side).primary (0+offset)

theorem sameClock (render old) : display render old true = display render old false := rfl

structure Instance (e : Edition) (old side : Bool) : Prop where
  spreadReads : Spread side
  fresh : ∀ proto fn h, DateAccess.Received proto fn h
  valid : Temporal.ISO.zoneOffset (india side) = none ∧
    DateMirror.Zone (NamedZone.registry (table old)) (india side)
  slotRead : select e (india side) (table old) = some (resolved e old side)
  property : ResultField.Fresh "timeZone" (some (text (resolved e old side)))
  clips : ∀ (slots : Slots) owner (h : Heap Unit) ops p, slots owner Service.dateTime.name = true →
    DateClip.run slots owner ops p h zero none false = some (.normal (0,none),h)

theorem instanceOf (e old side) : Instance e old side :=
  ⟨spread side,DateAccess.received,accessible old side,selected e old side,
    ResultField.fresh _ _,fun _ _ h ops p yes => epoch h yes ops p⟩

inductive Result where
  | accepted | fail (index : Nat) (got required : Text)
  deriving Repr,DecidableEq,Lean.ToExpr

def result (e old) (render : Text → Int → Text) :=
  let a := display render old true
  let b := display render old false
  if a ≠ b then Result.fail 0 a b
  else if !agrees e old true then .fail 1 (resolved e old true) (india true)
  else if !agrees e old false then .fail 2 (resolved e old false) (india false)
  else .accepted

theorem retained (old render) : result .identifier old render = .accepted := by
  rw [result,ite_eq_right (not_not_intro (sameClock render old)),preserved,preserved];rfl

theorem oldPrimary (render) : result .primary true render = .fail 2 (india true) (india false) := by
  rw [result,ite_eq_right (not_not_intro (sameClock render true)),primary,primary];rfl

theorem newPrimary (render) : result .primary false render = .fail 1 (india false) (india true) := by
  rw [result,ite_eq_right (not_not_intro (sameClock render false)),primary];rfl

end JsProof.Objects.Intl.ClockAlias

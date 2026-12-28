import ObjectRegExpEscapeInvoke
import ObjectStringSeriesUnits
import Test262RegExpIdentity
import Test262StringPositionRead

/-! Projected fresh realm for RegExp.escape and String.fromCharCode.
Every lookup is an ordinary read. The formal parameter count and
intrinsic name come from the same §18 table used by method traits. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpEscape
open Objects
open Values (Text)
open StringScripts (World proto)
open RegExpMatch (Lookup Resolved resolved)
open PrimitiveHome (key)
open BoxedBrand (link)

def method (name : String) := proto 1
  [(Assign.lengthKey,.data (.primitive (.number (.ofNat 1))) false false true),
   (key "name",.data (.primitive (.text (Assignments.ascii name))) false false true)]

def initial : World := ⟨[{},proto 0,proto 0 [(key "RegExp",link 3),(key "String",link 4),
    (key "TypeError",link 7)],proto 1 [(key "escape",link 5)],proto 1 [(key "fromCharCode",link 6)],
    method "escape",method "fromCharCode",proto 1],{}⟩

def escapeRefs : List Lookup := [⟨2,key "RegExp",.object 3⟩,⟨3,key "escape",.object 5⟩]
def fromRefs : List Lookup := [⟨2,key "String",.object 4⟩,⟨4,key "fromCharCode",.object 6⟩]
def errorRef : Lookup := ⟨2,key "TypeError",.object 7⟩

structure Installed : Prop where
  escape : Resolved initial escapeRefs
  fromCodes : Resolved initial fromRefs
  typeError : errorRef.Read initial
  escaped : Properties.Method.mk ["RegExp"] "escape" "escape" 1 ∈ Properties.standard "RegExp"
  units : Properties.Method.mk ["String"] "fromCharCode" "fromCharCode" 1 ∈
    Properties.standard "String"

theorem installed : Installed :=
  ⟨resolved rfl,resolved rfl,Lookup.read rfl,StringPosition.listed 0 rfl,StringPosition.listed 0 rfl⟩

inductive Units : List Nat → Text → Prop where
  | nil : Units [] []
  | cons : Strings.Series.Singleton u → Units us tail → Units (u :: us) (u :: tail)

theorem units (ok : Text.Valid s) : Units s s := by
  induction s with
  | nil => exact .nil
  | cons u us ih =>
    exact .cons (Strings.Series.single (ok _ (.head _)))
      (ih (fun _ h => ok _ (.tail _ h)))

def output (s : Text) := match Objects.RegExpEscape.invoke initial (.object 3) (.primitive (.text s)) with
  | some (.normal value,_) => some value
  | _ => none

def Escaped (s out : Text) :=
  Resolved initial escapeRefs ∧
    Objects.RegExpEscape.invoke initial (.object 3) (.primitive (.text s)) =
      some (.normal out,initial) ∧ Objects.RegExpEscape.Returned s out

theorem escaped (ok : output s = some out) : Escaped s out := by
  unfold output at ok
  split at ok
  next v h ran =>
    cases ok
    obtain ⟨good,rfl⟩ := Objects.RegExpEscape.invoke_iff.mp ran
    exact ⟨installed.escape,ran,good⟩
  next => cases ok

end JsProof.Test262.RegExpEscape

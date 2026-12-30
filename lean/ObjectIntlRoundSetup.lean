import ObjectIntlDigitsLiteral
import ObjectIntlRoundFormat

/-!
SetNumberFormatDigitOptions on a strict fragment of plain data
properties. ToNumber and ToString for the supported slots are the
identity on primitive Numbers and Strings. Unrecognized doubled names
ending in DigitsDigits remain present but are never queried.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Round
open Values (Text)
open Digits.Access (peek literal Entries)
open Options (ascii)

def mode : Value → Option Mode
  | .primitive .undef => some .halfExpand
  | .primitive (.text s) =>
    if s = ascii "ceil" then some .ceil
    else if s = ascii "floor" then some .floor
    else if s = ascii "expand" then some .expand
    else if s = ascii "trunc" then some .trunc
    else if s = ascii "halfCeil" then some .halfCeil
    else if s = ascii "halfFloor" then some .halfFloor
    else if s = ascii "halfExpand" then some .halfExpand
    else if s = ascii "halfTrunc" then some .halfTrunc
    else if s = ascii "halfEven" then some .halfEven
    else none
  | _ => none

def grouping : Value → Option Bool
  | .primitive .undef => some false
  | .primitive (.flag false) => some true
  | _ => none

def display : Value → Option Bool
  | .primitive .undef => some false
  | .primitive (.text s) =>
    if s = ascii "auto" then some false
    else if s = ascii "stripIfInteger" then some true else none
  | _ => none

def width : Value → Option Nat
  | .primitive .undef => some 1
  | .primitive (.number n) =>
    if Constraint.within 1 21 n then some (Digits.rounded n) else none
  | _ => none

def resolve (o : Object) : Option Settings := do
  let a ← Digits.Access.read o
  let .ok slots := Digits.check a .decimal | none
  let w ← width (peek o "minimumIntegerDigits")
  let m ← mode (peek o "roundingMode")
  let strip ← display (peek o "trailingZeroDisplay")
  let ungrouped ← grouping (peek o "useGrouping")
  return ⟨slots,m,w,strip,ungrouped⟩

structure SettingsOf (o : Object) (s : Settings) : Prop where
  digits : ∃ a, Digits.Access.Read o a ∧ Digits.Evaluated a .decimal (.ok s.slots)
  integer : width (peek o "minimumIntegerDigits") = some s.width
  round : mode (peek o "roundingMode") = some s.direction
  trailing : display (peek o "trailingZeroDisplay") = some s.strip
  grouping : Round.grouping (peek o "useGrouping") = some s.ungrouped

theorem configured {o s} (ok : resolve o = some s) : SettingsOf o s := by
  unfold resolve at ok
  obtain ⟨a,input,ok⟩ := Assign.bind_some_iff.mp ok
  cases digit : Digits.check a .decimal with
  | error reason => rw [digit] at ok; contradiction
  | ok slots =>
    rw [digit] at ok
    obtain ⟨w,num,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨m,md,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨z,tz,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨g,group,ok⟩ := Assign.bind_some_iff.mp ok
    cases ok
    exact ⟨⟨_,Digits.Access.interpreted input,Digits.evaluated digit⟩,num,md,tz,group⟩

def scene (xs : Entries) : Heap Unit := ⟨[{},literal xs],()⟩
theorem gets (xs : Entries) (call : Calls Unit) :
    Digits.Access.Walk call (scene xs) 1 (literal xs) (Options.names .number) :=
  Digits.Access.walk call rfl rfl (Digits.Access.plain xs) _

end JsProof.Objects.Intl.Round

import Test262DateDefaultRowsWorld
import ObjectDateHint

/-! The only ordinary first attempt is toString. A replacement valueOf body is callable and checks for the empty argument list, but is not reached after this primitive result. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.DateDefaultRows
open Objects Objects.Dates
open Values (Number Datum Text)
open GeneratorMeta (V key num ascii)
open DatePeerCopy (Origin initial)
open Conversion (toStringKey valueOfKey)
open Conversion.Exotic (argument Converts)

abbrev H := Heap Unit
def self : V := .object 20
def inert : Calls Unit := fun _ _ _ m => (.typeError,m)

def ordinary (h : Frame) (o : Origin) (c : Change) : Conversion.Operations Unit where
  get m i k := Objects.get inert m i k (.object i) 2
  callable _ v := match v with
    | .object i => i == o.root+7 || i == o.root+5 || i == o.root+6 || i == 21
    | _ => false
  call m f receiver args := do
    let .object i := f | none
    guard (receiver = self ∧ args = [])
    if i = o.root + 5 then
      Display.run .full h.zone {localDate h o c with heap:=m} receiver
    else if i = 21 then
      match c with
      | .value a => some (.normal (.primitive a),m)
      | .string b => some (.normal (.primitive b.datum),m)
      | .none => none
    else none

def ops (h : Frame) (o : Origin) (c : Change) : Conversion.Operations Unit :=
  let plain := ordinary h o c
  {plain with call := fun m f receiver args => do
    if f = .object (o.root+7) then
      let [hint] := args | none
      Dates.ToPrimitive.run plain m receiver hint
    else plain.call m f receiver args}

def area (h : Frame) (o : Origin) (c : Change) := (localDate h o c).heap

theorem displayed (h : Frame) (o : Origin) (c : Change) :
    Display.run .full h.zone (localDate h o c) self = some (.normal h.text,area h o c) :=
  Display.present (created h o c).slot (rendered h.toHost)

theorem pristine (h : Frame) (o : Origin) :
    (∀ call, Get call (area h o .none) 20 toStringKey self 2
      (.normal (.object (o.root+5)),area h o .none)) ∧
    Display.Steps .full h.zone (makeDate h o) self (.normal h.text,area h o .none) :=
  ⟨by cases o <;> exact fun _ => get_iff.mpr rfl,Display.sound (displayed h o .none)⟩

theorem overridden (h : Frame) (o : Origin) (d : Datum) :
    (∀ call, Get call (area h o (.value d)) 20 valueOfKey self 2
      (.normal (.object 21),area h o (.value d))) ∧
    (ordinary h o (.value d)).call (area h o (.value d)) (.object 21) self [] =
      some (.normal (.primitive d),area h o (.value d)) := by
  cases o <;> exact ⟨fun _ => get_iff.mpr rfl,rfl⟩

def first : Origin → Change → ObjectId
  | _,.string _ => 21
  | o,_ => o.root+5

theorem attempt (h : Frame) (o : Origin) (c : Change) :
    Conversion.Attempts (ordinary h o c) (area h o c) 20 toStringKey
      (.normal (some (.primitive (c.output h.toHost))),area h o c) := by
  have got : (ordinary h o c).get (area h o c) 20 toStringKey =
      some (.normal (.object (first o c)),area h o c) := by cases o <;> cases c <;> rfl
  have yes : (ordinary h o c).callable (area h o c) (.object (first o c)) = true := by
    cases o <;> cases c <;> rfl
  have call : (ordinary h o c).call (area h o c) (.object (first o c)) self [] =
      some (.normal (.primitive (c.output h.toHost)),area h o c) := by
    cases c with
    | none => cases o <;> exact displayed h _ .none
    | value d => cases o <;> exact displayed h _ (.value d)
    | string a => cases o <;> rfl
  exact Conversion.Attempts.called (out:=(.normal (.primitive (c.output h.toHost)),area h o c))
    got yes call

end JsProof.Test262.DateDefaultRows

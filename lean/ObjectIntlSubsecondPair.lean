import ObjectIntlDateAccess

/-!
ECMA-402 §11.5.9. Perform ToNumber on the left Date and then
the right Date in one realm. Both own distinct internal slots and
inherit the same unmodified Date prototype. The slot map used by
Date.prototype.valueOf is shared through both calls.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Subsecond
open Dates (World Epoch)
open Conversion (Operations)
open DatePrimitive (prototype)
open DateClip (method)

def heap : Heap Unit := ⟨[{prototype:=some 1},prototype,{},{},{prototype:=some 1}],()⟩
def world (h : Heap Unit) (a b : Int) : World Unit :=
  ⟨h,fun id => if id = 0 then some (.finite a) else if id = 4 then some (.finite b) else none⟩

def inner (a b : Int) : Operations Unit :=
  {DatePrimitive.inner a with call := fun h fn self args => do
    guard (fn = .object 3 ∧ args = [])
    let (answer,t) ← Dates.enter (world h a b) self args fun _ e _ w =>
      some (.normal (DateClip.value (match e with
        | .invalid => .nan | .finite n => .ofInt n)),w)
    return (answer,t.heap)}

def outer (a b : Int) : Operations Unit :=
  {inner a b with call := fun h fn self args => do
    guard (fn = .object 2)
    let [hint] := args | none
    Dates.ToPrimitive.run (inner a b) h self hint }

def ops (a b : Int) (codec : Strings.Codec) : Strings.Ops Unit :=
  ⟨codec,outer a b,0,fun _ _ => none⟩

theorem pair {a b : Int} (left : (Epoch.finite a).Valid) (right : (Epoch.finite b).Valid)
    {slots : Slots} {owner} (hit : slots owner Service.dateTime.name = true)
    (codec : Strings.Codec) (proto : ObjectId) (parts : Bool) :
    DateClip.pair slots owner (ops a b codec) proto heap (.object 0) (.object 4) parts =
      some (.normal (a,some b),heap) := by
  let op := ops a b codec
  have branded : slots owner (method parts).service.name = true := by cases parts <;> exact hit
  have measured : Endpoints.normalize (method parts) op proto heap (.object 0) (.object 4) =
      some (Endpoints.finish proto (.instant (.ofInt a)) (.instant (.ofInt b)) heap) :=
    by cases parts <;> rfl
  rw [DateClip.pair,Endpoints.run,Intl.accepts branded]
  change Outcome.after (Endpoints.normalize (method parts) op proto heap (.object 0) (.object 4)) _ = _
  rw [measured,Endpoints.finish,Endpoints.Measure.bad,Endpoints.Measure.bad,
    Dates.TimeClip.exact left,Dates.TimeClip.exact right]
  change some (DateClip.result proto heap (DateClip.clipped (Dates.TimeClip.run (.ofInt a))
    (some (Dates.TimeClip.run (.ofInt b))))) = _
  rw [Dates.TimeClip.exact left,Dates.TimeClip.exact right]
  rfl

end JsProof.Objects.Intl.Subsecond

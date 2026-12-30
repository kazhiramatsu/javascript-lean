import ObjectIntlDateString

/-!
Throw only after both ToNumber conversions, preserving the heap left by the date. An abrupt second conversion still wins over an invalid first argument. No locale-dependent range formatting can run.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DateString
open Values (Number Text)
open Endpoints (Measure Converted convert finish raise)
open DateClip (method)
variable {S : Type} {ops : Strings.Ops S} {brand : Slots} {i proto : ObjectId}
  {h t : Heap S} {a : Measure} {n : ObjectId} {parts : Bool} {s : Text}

theorem first (slot : brand i Service.dateTime.name = true)
    (nan : ops.codec.parse s = some .nan)
    (read : Converted (method parts) ops h (.object n) (.normal a,t)) :
    Endpoints.run (method parts) brand ops proto h (.object i) [text s,.object n] =
      some (raise proto t) := by
  rw [ordered slot (x:=text s) (y:=.object n) rfl (string_number nan h parts) read,
    Endpoints.first_bad rfl]

theorem second (slot : brand i Service.dateTime.name = true)
    (nan : ops.codec.parse s = some .nan)
    (read : Converted (method parts) ops h (.object n) (.normal a,t)) :
    Endpoints.run (method parts) brand ops proto h (.object i) [.object n,text s] =
      some (raise proto t) := by
  rw [ordered slot (x:=.object n) (y:=text s) rfl read (string_number nan t parts),
    Endpoints.other_bad rfl]

theorem overrides {e : Value} (slot : brand i Service.dateTime.name = true)
    (nan : ops.codec.parse s = some .nan)
    (abrupt : Converted (method parts) ops h (.object n) (.throwValue e,t)) :
    Endpoints.run (method parts) brand ops proto h (.object i) [text s,.object n] =
      some (.throwValue e,t) := by
  have ready : brand i (method parts).service.name = true := by cases parts <;> exact slot
  have l : convert (method parts) ops h (text s) = some (.normal (.instant .nan),h) :=
    Strings.coerce_iff.mpr (string_number nan h parts)
  have r : convert (method parts) ops h (.object n) = some (.throwValue e,t) :=
    Strings.coerce_iff.mpr abrupt
  rw [Endpoints.run,Intl.accepts ready]
  change Endpoints.normalize (method parts) ops proto h (text s) (.object n) = _
  rw [Endpoints.normalize,ite_eq_right (show Endpoints.missing (text s) (.object n) ≠ true from fun h => Bool.noConfusion h)]
  rw [l]
  change Outcome.after (convert (method parts) ops h (.object n))
    (fun z w => some (finish proto (.instant .nan) z w)) = _
  rw [r]; rfl

end JsProof.Objects.Intl.DateString

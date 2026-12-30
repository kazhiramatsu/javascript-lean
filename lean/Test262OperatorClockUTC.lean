import Test262OperatorClockLaws
import ObjectDateDisplay

/-!
Connect the parametric rendering to the existing UTC formatter with an optional host-supplied zone name, and expose a change of this name.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.OperatorClock
set_option maxHeartbeats 1800000
open JsProof.Values (Text Number Datum)
open JsProof.Objects
open GeneratorMeta (V key str flag num ascii)
open BinaryScript (Call State World record)

open Dates.Display (render)

theorem timezone {tz : Option Text} {s : Text} (ok : render .full tz (.finite 0) = some s)
    (h : World) :
    Dates.Display.Steps .full tz {allocated with heap := h} date (.normal (text s),h) ∧
    Dates.Display.run .full tz {allocated with heap := h} date = guarded s h date [] := by
  have slot : ({allocated with heap := h} : Dates.World State).internal nowId =
      some (.finite 0) := rfl
  have shown := Dates.Display.present slot ok
  exact ⟨Dates.Display.sound shown,shown.trans (honest s h).symm⟩

theorem rendered_ok {tz : Option Text} {s : Text} (ok : render .full tz (.finite 0) = some s)
    {r : Row} (verified : r.check = true) :
    Dates.Display.Steps .full tz allocated date (.normal (text s),allocated.heap) ∧
    Passed s s r := ⟨(timezone ok allocated.heap).1,(check_iff r s).mp verified⟩

theorem changed_zone {old newZone : Option Text} {s t : Text}
    (a : render .full old (.finite 0) = some s)
    (b : render .full newZone (.finite 0) = some t) (different : s ≠ t) :
    Dates.Display.Steps .full old allocated date (.normal (text s),allocated.heap) ∧
    Dates.Display.Steps .full newZone allocated date (.normal (text t),allocated.heap) ∧
    ¬ Passed s t (.suffix .zero (ascii "0")) :=
  ⟨(timezone a allocated.heap).1,(timezone b allocated.heap).1,changed different⟩

end JsProof.Test262.OperatorClock

import Test262DateDefaultRowsCall

/-! Both the default hint and an explicit string hint use the Date exotic hook, then stop at the first primitive. -/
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

theorem through_hook (h : Frame) (o : Origin) (c : Change) (order : Option Conversion.Hint)
    (pref : Dates.ToPrimitive.preference (argument order) = some .string) :
    Converts (ops h o c) 0 (area h o c) order self
      (.normal (.primitive (c.output h.toHost)),area h o c) := by
  have methods : Dates.ToPrimitive.Steps (ordinary h o c) (area h o c) (argument order) self
      (.normal (.primitive (c.output h.toHost)),area h o c) :=
    .methods (p:=.string) pref (.immediate (attempt h o c))
  have hook : (ops h o c).get (area h o c) 20 (.symbol 0) =
      some (.normal (.object (o.root+7)),area h o c) := by cases o <;> cases c <;> rfl
  exact Conversion.Exotic.FromObject.called (ops:=ops h o c) (hint:=order)
    (out:=(.normal (.primitive (c.output h.toHost)),area h o c))
    hook rfl (by cases o <;> rfl) (by cases o <;> exact Dates.ToPrimitive.run_iff.mpr methods)

theorem converted (h : Frame) (o : Origin) (c : Change) :
    Converts (ops h o c) 0 (area h o c) none self
      (.normal (.primitive (c.output h.toHost)),area h o c) :=
  through_hook h o c none rfl

theorem key_conversion (h : Frame) (o : Origin) (c : Change) :
    Converts (ops h o c) 0 (area h o c) (some .string) self
      (.normal (.primitive (c.output h.toHost)),area h o c) :=
  through_hook h o c _ rfl

end JsProof.Test262.DateDefaultRows

import ObjectIntlDateClip
import ObjectDateArgument
import ObjectIdentityCompare

/-!
ECMA-262 §§7.1.4, 21.4.2.1 and ECMA-402's numeric date arguments. The legacy Date constructor accepts an ISO string as date syntax. Formatting the string itself uses Number conversion instead. An object never compares SameValue to primitive NaN, including an invalid Date.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DateString
open Values (Number Text)
open Dates (Epoch)
open Endpoints (Measure Converted convert finish raise)
variable {S A : Type} {s : Text} {e : Epoch}

def text (s : Text) := Value.primitive (.text s)

theorem constructed (iso : Dates.Canonical.Parsed s e) (ops : Strings.Ops S) (w : Dates.World S) :
    Dates.Argument.Steps ops.conversion ops.toPrimitive w (text s) (.normal e,w.heap) :=
  .other rfl (.value (Conversion.Exotic.run_iff.mp rfl) ⟨e,iso,iso.clipped,rfl⟩)

def fresh (w : Dates.World S) (proto : ObjectId) (e : Epoch) :=
  w.push {prototype:=some proto} (some e)

theorem allocated (w : Dates.World S) (proto : ObjectId) (e : Epoch) :
    let i := w.heap.nodes.length
    let t := fresh w proto e
    w.heap.node i = none ∧ t.heap.node i = some {prototype:=some proto} ∧
    t.internal i = some e ∧ w.extendsHeap t ∧
    Identity.same (.object i) (.primitive (.number .nan)) = false := by
  obtain ⟨a,b,c,d⟩ := w.pushed {prototype:=some proto} (some e)
  exact ⟨a,b,c,d,rfl⟩

variable {ops : Strings.Ops S} {brand : Slots} {i : ObjectId}

theorem string_number (nan : ops.codec.parse s = some .nan) (h : Heap S) (parts : Bool) :
    Converted (DateClip.method parts) ops h (text s) (.normal (.instant .nan),h) := by
  refine .value (Conversion.Exotic.run_iff.mp rfl) ?_
  rw [Endpoints.primitive,ite_eq_left (show (DateClip.method parts).service = .dateTime by cases parts <;> rfl)]
  change ((ops.codec.parse s).map Completion.normal).map (Completion.map Measure.instant) =
    some (.normal (.instant .nan))
  rw [nan];rfl

theorem invalid (nan : ops.codec.parse s = some .nan)
    (slot : brand i Service.dateTime.name = true) (h : Heap S) (p : ObjectId) (now : Number)
    (k : DateInput.Next S A) :
    DateInput.run brand (.object i) ops p now (text s) h k = some (DateInput.exception p h) := by
  rw [DateInput.ready slot]
  exact DateInput.invalid (by intro h;cases h) (string_number nan h false) rfl p now k

theorem ordered {x y : Value} {h t u : Heap S} {a b : Measure} {parts : Bool}
    (slot : brand i Service.dateTime.name = true)
    (given : Endpoints.missing x y = false)
    (l : Converted (DateClip.method parts) ops h x (.normal a,t))
    (r : Converted (DateClip.method parts) ops t y (.normal b,u))
    (p : ObjectId) :
    Endpoints.run (DateClip.method parts) brand ops p h (.object i) [x,y] =
      some (finish p a b u) := by
  have ready : brand i (DateClip.method parts).service.name = true := by cases parts <;> exact slot
  rw [Endpoints.run,Intl.accepts ready]
  change Endpoints.normalize _ _ _ _ x y = _
  have left : convert (DateClip.method parts) ops h x = some (.normal a,t) := Strings.coerce_iff.mpr l
  have right : convert (DateClip.method parts) ops t y = some (.normal b,u) := Strings.coerce_iff.mpr r
  rw [Endpoints.normalize,given,ite_eq_right (by decide : false ≠ true),left]
  change Outcome.after (convert (DateClip.method parts) ops t y) (fun z w => some (finish p a z w)) = _
  rw [right]
  rfl

end JsProof.Objects.Intl.DateString

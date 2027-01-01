import FlowIntrinsicPresenceProbe

/-!
Order-sensitive consequences for arbitrary conversion hooks.
A prototype call can throw its original value while converting even
when its receiver is null. A static call fails on that receiver without
conversion. A normal conversion may update the subsequent lookup.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.OwnProbeComposition
open Objects OwnCheck IntrinsicPlans
open GeneratorMeta (V flag)
open Flow (Runs)
open Flow.Effect (Implements)
open Flow.ObjectEffect (lift next atomic chain)
variable {S : Type} {sys : Machine S} {h t u : Heap S} {i : ObjectId}
  {k : Key} {recv input : V} {sym : SymbolId} {vis : Probe.Visible}
  {api : OwnCheck.API} {ops : Conversion.Operations S} {out : Objects.Completion V}

theorem static_first (bad : Probe.Boxed h recv (.typeError,h)) :
    Trace (invoke ops sym vis .hasOwn recv input) h .typeError h :=
  trace_iff.mpr (Probe.static_rejects_first bad)

theorem conversion_first {e : V} (prototype : api ≠ .hasOwn)
    (error : Conversion.Exotic.Converts ops sym h (some .string) input (.throwValue e,t)) :
    Trace (invoke ops sym vis api recv input) h (.throwValue e) t :=
  trace_iff.mpr (Probe.prototype_throws_first prototype error)

theorem conversion_kept (prototype : api ≠ .hasOwn)
    (key : Probe.Keyed ops sym h input (.normal k,t))
    (bad : Probe.Boxed t recv (.typeError,t)) :
    Trace (invoke ops sym vis api recv input) h .typeError t :=
  trace_iff.mpr (Probe.prototype_rejects_after prototype key bad)

theorem current_value {o : Object} (shown : vis i k = true)
    (key : Probe.Keyed ops sym h input (.normal k,t)) (found : t.node i = some o) :
    Trace (invoke ops sym vis api (.object i) input) h
      (.normal (flag (Probe.answer api (o.own k)))) t :=
  trace_iff.mpr (Probe.object_result shown key found)

theorem without_getter {o : Object} {g s e c} (shown : vis i k = true)
    (key : Probe.Keyed ops sym h input (.normal k,t)) (found : t.node i = some o)
    (slot : o.own k = some (.accessor g s e c)) :
    Trace (invoke ops sym vis api (.object i) input) h
      (.normal (flag (if api = .propertyIsEnumerable then e else true))) t :=
  trace_iff.mpr (Probe.never_calls_accessor shown key found slot)

theorem not_visible (hide : vis i k = false)
    (key : Probe.Keyed ops sym h input (.normal k,t)) :
    ¬ Trace (invoke ops sym vis api (.object i) input) h out u := by
  intro ran
  have eq := Probe.run_iff.mpr (trace_iff.mp ran)
  have no : Probe.inspect vis api i k t = none := by
    rw [Probe.inspect,hide]
    rfl
  cases api with
  | hasOwn =>
    change Probe.via (Probe.toKey ops sym h input)
      (Probe.inspect vis .hasOwn i) = some (out,u) at eq
    rw [Probe.via,Probe.toKey_iff.mpr key] at eq
    cases no.symm.trans eq
  | hasOwnProperty | propertyIsEnumerable =>
    rw [Probe.run,Probe.via,Probe.toKey_iff.mpr key] at eq
    · cases no.symm.trans eq
    · intro bad; cases bad

end JsProof.Test262.OwnProbeComposition

import Test262ObjectValues
import Test262PropertyResults
import Test262ConstantProbe

/-!
Ordinary, non-enumerable data in a fresh intrinsic realm. A propertyHelper
write and delete have a unique final heap. The non-configurable case assumes
a frozen property, as on a built-in constructor's prototype slot.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.DataProbe
open Objects
open GeneratorMeta (V str)

theorem registered {x : String} (ms : Properties.Table)
    (ok : ms.any (fun m => decide (m.key = x)) = true) :
    ∃ c, c ∈ ms ∧ c.key = x := by
  revert ok
  induction ms with
  | nil => intro h; cases h
  | cons m ms ih =>
    rw [List.any_cons,Bool.or_eq_true,decide_eq_true_eq]
    rintro (hit | tail)
    · exact ⟨m,.head _,hit⟩
    · obtain ⟨c,mem,key⟩ := ih tail
      exact ⟨c,.tail _ mem,key⟩

structure Slot where
  key : Key
  initial : V
  writable : Bool
  configurable : Bool

def Slot.descriptor (s : Slot) : Descriptor :=
  .data s.initial s.writable false s.configurable

def trial := str "unlikelyValue"

def Outcome {S : Type} (s : Slot) (call : Calls S) (h : Heap S) (i : ObjectId)
    (t : Heap S) : Prop :=
  if s.configurable then
    Properties.Probed call h i s.key s.initial trial s.writable t
  else
    Constants.FrozenProbe call h i s.key s.initial trial ∧ t = h

def After {S : Type} (s : Slot) (h : Heap S) (i : ObjectId) (t : Heap S) : Prop :=
  if s.configurable then ∃ o, t.node i = some o ∧ o.own s.key = none
  else t = h

theorem executes {S : Type} (s : Slot) (call : Calls S) {h : Heap S} {i : ObjectId}
    {o : Object} (node : h.node i = some o) (own : o.own s.key = some s.descriptor)
    (frozen : s.configurable = false → s.writable = false) (different : s.initial ≠ trial) :
    ∃ t, Outcome s call h i t ∧ After s h i t ∧
      ∀ u, Outcome s call h i u → u = t := by
  unfold Outcome After
  rw [Slot.descriptor] at own
  cases attr : s.configurable with
  | false =>
    rw [attr,frozen attr] at own
    exact ⟨h,⟨Constants.frozen_probe call node own different,rfl⟩,rfl,
      fun _ ok => ok.2⟩
  | true =>
    rw [attr] at own
    obtain ⟨t,run⟩ := Properties.probed call node own different
    exact ⟨t,run,run.absent,fun _ ok => Properties.Probed.deterministic ok run⟩

end JsProof.Test262.DataProbe

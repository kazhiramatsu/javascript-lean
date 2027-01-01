import JSourceNamedCut

/-! Install the alias between String construction and member
    assignment. Compare the receiver in both final stores. The
    surrounding global object is different by construction. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open JsProof.Test262

attribute [local irreducible] JsProof.JSCert.Concrete.op

open Typed.Invariant.Control Script
variable {cfg : Input} {st post : E .t_state} {mode w e c : Bool}
  {name word : Text} {v : Objects.Value} {i : Nat}

variable {p : StringAccess} {o : Objects.Object} {out : E .t_out}
  {cx : E .t_execution_ctx}
open Typed.Invariant.Script.Global hiding Key

open JsProof.Test262.BoxedBrand (freshId)

def Named.Trace (p : StringAccess) (valid : Text.Representable name) (cfg : Input)
    (mode configurable : Bool) : Prop :=
  Execution.Derives cfg (StringGet.entry (p.job.setup true) p.job.valid (Global.entry mode)) ∧
  (StringBox.reply p.job.valid).val = normalOut p.job.before.val (loc 65537) ∧
  p.Installed cfg mode p.job.commit ∧
  (∀ call : Objects.Calls BoxedBrand.State, ∀ outcome,
    Objects.Set call (StringExotic.heap p.job.text) freshId (.string p.job.word)
      (.primitive p.job.value) (.object freshId) 3 outcome ↔
    outcome = (.normal true,p.job.world true)) ∧
  ∃ st, ∃ h : Named.Box p st name configurable (Named.tableOf p),
    Property.Frame p.job.before st Property.root name ∧
    Named.install p.job.before st valid.1 (.object 65537) configurable ∧
    h.Follows cfg mode ∧
    Named.Box p h.next name configurable (Named.written p (Named.tableOf p)) ∧
    getObj h.next.val p.job.ptr.val = getObj p.job.commit.val p.job.ptr.val

theorem Named.parallel (project : Projects (Execution.Derives cfg))
    (missing : p.job.current = none) (mode : Bool) :
    p.Installed cfg mode p.job.commit :=
  StringAccess.installed project (p.job.created missing cfg (Global.entry mode) mode)
    (word:=p.job.word) (x:=p.job.value) rfl p.bound p.literal

theorem Named.trace_iff (project : Projects (Execution.Derives cfg))
    (valid : Text.Representable name) (allowed : Property.admits name = true)
    (missing : p.job.current = none) :
    Named.Trace p valid cfg mode c ↔ p.job.word ≠ Restore.decimalUnits := by
  constructor
  · rintro ⟨_,_,_,_,_,h,_,_,yes,_⟩
    exact (h.follow_iff project missing mode).mp yes
  · intro ok
    obtain ⟨post,h,step,install⟩ := Named.allocate p valid allowed c
    have changed := h.changed project
    refine ⟨(StringGet.invoked cfg (Global.entry mode) p.job.valid).2,
      StringBox.returns p.job.valid, Named.parallel project missing mode, ?_,post,h,step,install,
      (h.follow_iff project missing mode).mpr ok,changed,?_⟩
    · intro call
      have both := (p.job.set call).1
      rw [missing] at both
      exact both
    · exact changed.layout.ready.found.trans (p.job.layout true).layout.ready.found.symm

theorem Named.matches (project : Projects (Execution.Derives cfg))
    (valid : Text.Representable name) (allowed : Property.admits name = true)
    (missing : p.job.current = none) :
    Named.Trace p valid cfg mode c ↔ ∃ out, p.Old cfg mode out := by
  rw [Named.trace_iff project valid allowed missing]
  have both := (Named.parallel project missing mode).2.1
  exact ⟨fun ok => ⟨StringRef.exit p.job mode true,(both _).mpr ⟨ok,StringRef.normal_value p.job (.inl rfl)⟩⟩,
    fun ⟨_,run⟩ => ((both _).mp run).1⟩
end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Named.parallel
#print axioms JsProof.JSCert.Source.Named.trace_iff
#print axioms JsProof.JSCert.Source.Named.matches

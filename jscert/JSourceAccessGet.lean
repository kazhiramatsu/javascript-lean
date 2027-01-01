import JSourceAccessRun
import JSiteDataRefGet

/-! Reuse the very same reference for a subsequent GetValue. Once an
    ordinary own property was installed, even a previously problematic
    numeric spelling goes through the ordinary own-property branch. -/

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

variable {cfg : Input} {j : StringWrite} {mode enabled : Bool}
  {out : E .t_out} {l : T}

open Objects (Calls)
open JsProof.Test262.BoxedBrand (freshId)

def StringAccess.ref (p : StringAccess) (mode : Bool) :=
  F.ref_create_value_3 (F.value_object_1 p.job.ptr) p.job.key (StringDefine.throwing mode)

theorem StringAccess.reference (p : StringAccess) (mode : Bool) :
    (p.ref mode).val = PropertyRef.raw (1+65536) p.job.word mode :=
  PropertyRef.recover (StringRef.target p.job mode)

def StringAccess.support (p : StringAccess) (enabled : Bool) :=
  enabled || StringWrite.stable
    (Objects.StringIndex.base (some 70) p.job.text) p.job.text p.job.word

theorem StringAccess.support_iff (p : StringAccess) (cx : E .t_execution_ctx) :
    p.support enabled = true ↔
      StringGet.Unchanged cfg (p.job.after enabled) cx p.job.ptr p.job.name := by
  cases enabled with
  | false => exact StringWrite.get_iff p.job.heap _
  | true =>
    refine iff_of_true rfl ?_
    apply (StringGet.unchanged_iff (p.job.layout true) p.job.name).mpr
    intro missing
    change ((Objects.StringIndex.base (some 70) p.job.text).put (.string p.job.word)
      (.fresh (.primitive p.job.value))).own (.string p.job.word) = none at missing
    rw [Objects.Object.own_put] at missing
    contradiction

def StringAccess.get (p : StringAccess) (cfg : Input) (mode enabled : Bool)
    (r : E (.reply .t_value)) :=
  Execution.Derives cfg (.spec (p.job.after enabled) (p.environment mode)
    (F.spec_get_value_1 (p.ref mode)) r)

theorem StringAccess.reuse (p : StringAccess) (cfg : Input) (mode : Bool)
    (ok : p.support enabled = true) :
    let post := p.job.after enabled
    let h := p.job.world enabled
    ∃ x, (∀ call : Calls BoxedBrand.State, ∀ receiver outcome,
        Objects.Get call h freshId (.string p.job.word) receiver 3 outcome ↔
        outcome = (.normal (.primitive x),h)) ∧
      (∀ reply, p.get cfg mode enabled reply ↔
        reply.val = answer post.val (.val (.primitive x))) ∧
      p.get cfg mode enabled (F.ret_2 post (StringPut.item (.primitive x))) := by
  intro post h
  have agrees := (p.support_iff (cfg:=cfg) (p.environment mode)).mp ok
  have heap := p.job.layout enabled
  obtain ⟨x,read,run⟩ := StringGet.all_results (p:=p.job.setup enabled)
    (StringReject.created p.job.valid p.job.size) heap p.job.name
    (fun _ => p.job.licensed) cfg (p.environment mode)
  have complete : ∀ reply, p.get cfg mode enabled reply ↔
      reply.val = answer post.val (.val (.primitive x)) := by
    intro reply
    exact PropertyRef.get_iff (p.reference mode) (k:=p.job.key) heap.addressEq rfl
      heap.state.clean (StringPut.value (.primitive x))
      (fun out => (agrees out).trans (run out))
  exact ⟨x,read,complete,(complete _).mpr
    (PropertyRef.return_eq heap.state.clean (StringPut.value (.primitive x)))⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringAccess.reference
#print axioms JsProof.JSCert.Source.StringAccess.support_iff
#print axioms JsProof.JSCert.Source.StringAccess.reuse

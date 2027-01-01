import JSourceGlobal

/-! Complete internal [[DefineOwnProperty]] derivations. The read of
global.NaN and both dispatches are included. The ordinary-object model
receives the same object and patch and preserves the entire object. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Typed Objects Objects.Properties Erasure

open Values

def Global.read := F.spec_object_get_own_prop_2 Field.global Field.nanKey
def Global.reply : E (.reply .t_full_descriptor) :=
  F.ret_2 F.state_initial_0 (F.full_descriptor_some_1 (Field.attr Field.original))

def Global.proposal (y : Binary64) :=
  F.spec_object_define_own_prop_4 Field.global Field.nanKey (Field.desc (Field.patch y)) F.false_0

theorem Global.property :
    holds (F.object_property_4 F.state_initial_0 Field.global Field.nanKey
      (F.Some_1 (Field.attr Field.original))) := by
  obtain ⟨o,lookup,found⟩ := Field.found
  exact Field.property Global.clean.1 Global.clean.2 rfl lookup found

variable (cfg : Input) (c : E .t_execution_ctx)

theorem Global.own : Execution.Derives cfg (.spec F.state_initial_0 c Global.read Global.reply) :=
  Execution.Derives.red_spec_object_get_own_prop _ _ _ _ _ _ Global.getter
    (Execution.Derives.red_spec_object_get_own_prop_1_default _ _ _ _ _ _ Global.property
      (Execution.Derives.red_spec_object_get_own_prop_2_some_data _ _ _ _ _))

theorem Global.accepted (y : Binary64) (hy : Bits.isNaN y) :
    Execution.Derives cfg (.expr F.state_initial_0 c (Global.proposal y)
      (F.out_ter_2 F.state_initial_0 F.true_0)) :=
  Execution.Derives.red_spec_object_define_own_prop _ _ _ _ _ _ _ _ Global.setter
    (Execution.Derives.red_spec_object_define_own_prop_1_default _ _ _ _ _ _ _ _
      (Global.own cfg c)
      (Execution.Derives.red_spec_object_define_own_prop_2 _ _ _ _ _ _ _ _ _ _
        Global.extensible
        (Field.existing _ _ _ _ Bits.q0 y false false false _ _
          (.inr ⟨Bits.payloads.2.2.2.1,hy⟩))))

theorem Global.pair :
    Execution.Derives cfg (.expr F.state_initial_0 c (Global.proposal Bits.q0)
      (F.out_ter_2 F.state_initial_0 F.true_0)) ∧
    Execution.Derives cfg (.expr F.state_initial_0 c (Global.proposal Bits.q1)
      (F.out_ter_2 F.state_initial_0 F.true_0)) :=
  ⟨Global.accepted cfg c _ Bits.payloads.2.2.2.1,Global.accepted cfg c _ Bits.payloads.2.2.2.2⟩

theorem Global.preserved (y : Binary64) (hy : Bits.isNaN y) :
    let s := F.state_initial_0
    (∃ o, (getObj s.val Field.global.val).atN 0 = .obj o ∧
      define o (.string Field.key) (Field.patch y) = some o) ∧
    (∀ out, Execution.Derives cfg (.expr s c
       (Field.request Field.global Field.nanKey Field.original (Field.patch y)
         F.false_0 F.true_0) out) ↔ out = F.out_ter_2 s F.true_0) := by
  obtain ⟨o,lookup,found⟩ := Field.found
  have hk : Field.nanKey.val = units Field.key := rfl
  have hb : F.false_0.val.ok = true := by change no.ok = true; simp [no,flag,T.ok]
  have he : F.true_0.val.ok = true := by change yes.ok = true; simp [yes,flag,T.ok]
  have h := (Field.contains_iff Bits.q0 y false false false).mpr
    (.inr ⟨Bits.payloads.2.2.2.1,hy⟩)
  rw [Field.includes_iff] at h
  obtain ⟨_,update,unique⟩ := Field.observe cfg c Global.clean.1 Global.clean.2 hk hb he
    lookup found h
  exact ⟨⟨o,lookup,update⟩,unique⟩


end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Global.property
#print axioms JsProof.JSCert.Source.Global.own
#print axioms JsProof.JSCert.Source.Global.accepted
#print axioms JsProof.JSCert.Source.Global.pair
#print axioms JsProof.JSCert.Source.Global.preserved

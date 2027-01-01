import JRestoreStringDescriptor
import JExecutionIntro
import JTIntro

/-! From the guard to actual terminal derivations in the repaired and
reference relations, including the represented reply and original state.
Only the last two stages are covered here. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Restore
open Concrete Typed Erasure

open Objects

def commonLookup (cfg : Input) (st : E .t_state) (ctx : E .t_execution_ctx)
    (s : E .t_string) (k n : E .t_int) (d : E .t_full_descriptor) : Prop :=
  Execution.Derives cfg (.spec st ctx (F.spec_string_get_own_prop_6_3 s k n) (F.ret_2 st d)) ∧
  Typed.Derives cfg (.spec st ctx (F.spec_string_get_own_prop_6_3 s k n) (F.ret_2 st d))

theorem descriptorReturned {st : E .t_state} {d : E .t_full_descriptor}
    {result : Option Descriptor} (safe : st.val.ok = true) (rep : d.val = readDescriptor result) :
    (F.ret_2 st d).val = .node "specret_val" [st.val,readDescriptor result] := by
  change op {} "ret" [st.val,d.val] = _
  have ok : d.val.ok = true := by
    rw [rep]
    cases result <;> simp [readDescriptor,atom,T.ok]
  simp only [op,safe,ok,List.all_cons,List.all_nil]
  rw [rep]
  rfl

/-- For both tests the same bound check drives both relations. This
also identifies the concrete descriptor independently of either one. -/
theorem windowLookup (cfg : Input) (st : E .t_state) (ctx : E .t_execution_ctx)
    {s : E .t_string} {k n : E .t_int}
    (guarded : Execution.Guard.stringWindow s.val k.val n.val = true) :
    ∃ (u : List Nat) (i : Nat) (d : E .t_full_descriptor),
      s.val = units u ∧ k.val = .z i ∧ n.val = .z u.length ∧ i < 2147483648 ∧
      d.val = readDescriptor (StringIndex.property u (Assign.indexKey i)) ∧
      commonLookup cfg st ctx s k n d := by
  obtain ⟨u,i,hs,hk,hn,hi⟩ := (windowIff _ _ _).mp guarded
  have small : i < Arrays.maxLength := by unfold Arrays.maxLength; omega
  by_cases within : i < u.length
  · have test := (boundsGt hn hk).mpr (by omega)
    refine ⟨u,i,characterAt s k,hs,hk,hn,hi,?_,?_,?_⟩
    · rw [indexUnit u small within,characterWithin hs hk within]
      rfl
    · exact Execution.Derives.red_spec_object_get_own_prop_string_6_inbounds
        st ctx s k n test guarded
    · exact Typed.Derives.red_spec_object_get_own_prop_string_6_inbounds st ctx s k n test
  · have test := (boundsLe hn hk).mpr (by omega)
    refine ⟨u,i,F.full_descriptor_undef_0,hs,hk,hn,hi,?_,?_,?_⟩
    · rw [indexAbsent u small (Nat.le_of_not_lt within)]
      rfl
    · exact Execution.Derives.red_spec_object_get_own_prop_string_6_outofbounds
        st ctx s k n test guarded
    · exact Typed.Derives.red_spec_object_get_own_prop_string_6_outofbounds st ctx s k n test

theorem windowResult (cfg : Input) {st : E .t_state} (ctx : E .t_execution_ctx)
    {s : E .t_string} {k n : E .t_int}
    (safe : st.val.ok = true)
    (guarded : Execution.Guard.stringWindow s.val k.val n.val = true) :
    ∃ (u : List Nat) (i : Nat) (r : E (.reply .t_full_descriptor)),
      s.val = units u ∧ k.val = .z i ∧
      r.val = .node "specret_val"
        [st.val,readDescriptor (StringIndex.property u (Assign.indexKey i))] ∧
      Execution.Derives cfg (.spec st ctx (F.spec_string_get_own_prop_5_2 s (F.ret_2 st k)) r) ∧
      Typed.Derives cfg (.spec st ctx (F.spec_string_get_own_prop_5_2 s (F.ret_2 st k)) r) := by
  obtain ⟨u,i,d,hs,hk,hn,_,rep,repaired,original⟩ := windowLookup cfg st ctx guarded
  have len : n = F.String_length_1 s := Subtype.ext (hn.trans (stringLength hs).symm)
  exact ⟨u,i,F.ret_2 st d,hs,hk,descriptorReturned safe rep,
    Execution.Derives.red_spec_object_get_own_prop_string_5 st st ctx s k n _ len repaired,
    Typed.Derives.red_spec_object_get_own_prop_string_5 st st ctx s k n _ len original⟩

end JsProof.JSCert.Restore

#print axioms JsProof.JSCert.Restore.descriptorReturned
#print axioms JsProof.JSCert.Restore.windowLookup
#print axioms JsProof.JSCert.Restore.windowResult

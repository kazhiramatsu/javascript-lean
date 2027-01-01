import JSourceStringSelect

/-! A necessary and sufficient condition on the execution judgment,
including the full result. Every typed reference input here consists of
a string and integer encodings of the index and its actual length. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Typed Objects Objects.Properties Erasure

open Total Restore

def ByteIndex.reply (st : T) (u : List Nat) (i : Int) :=
  T.node "specret_val" [st,readDescriptor (ByteIndex.reference u i)]

variable {cfg : Input} {st : E .t_state} {cx : E .t_execution_ctx}
  {s : E .t_string} {k n : E .t_int} {u : List Nat} {i : Int}

theorem ByteIndex.character (hs : s.val = units u) (hk : k.val = .z i) :
    (characterAt s k).val =
      .attr (.data (.primitive (.text ((u.drop i.toNat).take 1))) false true false) := by
  apply characterResult
  change op {} "string_sub" [s.val,k.val,.z 1] = _
  rw [hs,hk,rawSubstring]
  rfl

attribute [local irreducible] JsProof.JSCert.Concrete.op

theorem ByteIndex.present_reply (safe : st.val.ok = true)
    (hs : s.val = units u) (hk : k.val = .z i) (within : i < u.length) :
    (F.ret_2 st (characterAt s k)).val = ByteIndex.reply st.val u i := by
  apply descriptorReturned safe
  rw [ByteIndex.reference,ite_eq_right (by omega)]
  exact ByteIndex.character hs hk

theorem ByteIndex.absent_reply (safe : st.val.ok = true) (outside : (u.length : Int) ≤ i) :
    (F.ret_2 st F.full_descriptor_undef_0).val = ByteIndex.reply st.val u i := by
  apply descriptorReturned safe
  rw [ByteIndex.reference,ite_eq_left outside]
  exact routedAtom {} r288

theorem ByteIndex.historical (cfg : Input) (cx : E .t_execution_ctx)
    (safe : st.val.ok = true) (hs : s.val = units u) (hk : k.val = .z i)
    (hn : n.val = .z u.length) :
    ∃ out : E (.reply .t_full_descriptor),
      Typed.Derives cfg (.spec st cx (F.spec_string_get_own_prop_6_3 s k n) out) ∧
      out.val = ByteIndex.reply st.val u i := by
  by_cases outside : (u.length : Int) ≤ i
  · exact ⟨_,Typed.Derives.red_spec_object_get_own_prop_string_6_outofbounds
      st cx s k n ((boundsLe hn hk).mpr outside), ByteIndex.absent_reply safe outside⟩
  · exact ⟨_,Typed.Derives.red_spec_object_get_own_prop_string_6_inbounds
      st cx s k n ((boundsGt hn hk).mpr (by omega)),ByteIndex.present_reply safe hs hk (by omega)⟩

theorem ByteIndex.necessary {x : E (.request .t_full_descriptor)}
    {out : E (.reply .t_full_descriptor)}
    (safe : st.val.ok = true) (run : Execution.Derives cfg (.spec st cx x out))
    (code : x.val = .node "spec_string_get_own_prop_6" [units u,.z i,.z u.length]) :
    (0 ≤ i ∧ i < 2147483648) ∧ out.val = ByteIndex.reply st.val u i := by
  cases ByteIndex.invert run code with
  | missing _ _ _ _ _ test guard =>
    have eq := ((Site.node_iff r862 _ _).mp code).2.1
    simp only [List.cons.injEq] at eq
    obtain ⟨hs,hk,hn,_⟩ := eq
    rw [hs,hk,hn] at guard
    have h := of_decide_eq_true (p := 0 ≤ i ∧ i < 2147483648 ∧
      (u.length : Int) = Int.ofNat u.length) guard
    exact ⟨⟨h.1,h.2.1⟩,ByteIndex.absent_reply safe ((boundsLe hn hk).mp test)⟩
  | present _ _ _ _ _ test guard =>
    have eq := ((Site.node_iff r862 _ _).mp code).2.1
    simp only [List.cons.injEq] at eq
    obtain ⟨hs,hk,hn,_⟩ := eq
    rw [hs,hk,hn] at guard
    have h := of_decide_eq_true (p := 0 ≤ i ∧ i < 2147483648 ∧
      (u.length : Int) = Int.ofNat u.length) guard
    exact ⟨⟨h.1,h.2.1⟩,ByteIndex.present_reply safe hs hk ((boundsGt hn hk).mp test)⟩

theorem ByteIndex.execution_iff (cfg : Input) (cx : E .t_execution_ctx)
    (safe : st.val.ok = true) (hs : s.val = units u) (hk : k.val = .z i)
    (hn : n.val = .z u.length) (out : E (.reply .t_full_descriptor)) :
    Execution.Derives cfg (.spec st cx (F.spec_string_get_own_prop_6_3 s k n) out) ↔
      (0 ≤ i ∧ i < 2147483648) ∧ out.val = ByteIndex.reply st.val u i := by
  constructor
  · intro run
    apply ByteIndex.necessary safe run
    change op {} "spec_string_get_own_prop_6" [s.val,k.val,n.val] = _
    rw [hs,hk,hn]
    exact (Site.node_iff r862 _ _).mpr ⟨rfl,rfl,by simp [units,T.ok]⟩
  · rintro ⟨⟨lo,hi⟩,eq⟩
    have guard : Execution.Guard.stringWindow s.val k.val n.val = true := by
      rw [hs,hk,hn]
      exact decide_eq_true (p := 0 ≤ i ∧ i < 2147483648 ∧
        (u.length : Int) = Int.ofNat u.length) ⟨lo,hi,rfl⟩
    by_cases outside : (u.length : Int) ≤ i
    · have same := Subtype.ext (eq.trans (ByteIndex.absent_reply safe outside).symm)
      rw [same]
      exact Execution.Derives.red_spec_object_get_own_prop_string_6_outofbounds
        st cx s k n ((boundsLe hn hk).mpr outside) guard
    · have same := Subtype.ext (eq.trans (ByteIndex.present_reply safe hs hk (by omega)).symm)
      rw [same]
      exact Execution.Derives.red_spec_object_get_own_prop_string_6_inbounds
        st cx s k n ((boundsGt hn hk).mpr (by omega)) guard


end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.ByteIndex.character
#print axioms JsProof.JSCert.Source.ByteIndex.present_reply
#print axioms JsProof.JSCert.Source.ByteIndex.absent_reply
#print axioms JsProof.JSCert.Source.ByteIndex.historical
#print axioms JsProof.JSCert.Source.ByteIndex.necessary
#print axioms JsProof.JSCert.Source.ByteIndex.execution_iff

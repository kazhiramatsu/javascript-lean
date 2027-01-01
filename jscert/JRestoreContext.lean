import JRestoreCollections

/-! Check the parts not covered by a legacy outer tag. There is no
assumption that the raw context or reference is already typable. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Restore
open Concrete Typed Erasure

def ContextReady (x : T) : Prop :=
  ∃ (l r : Slot "lexical_env") (v : Slot "value") (b : Slot "bool"),
    x = ctx l.val r.val v.val b.val ∧ Elements .t_env_loc l.val ∧
    Elements .t_env_loc r.val ∧ UTF16 v.val

theorem context {x : T} (shape : ContextReady x) : Has .t_execution_ctx x := by
  obtain ⟨l,r,v,b,rfl,hl,hr,hv⟩ := shape
  have make : op {} "execution_ctx_intro_same" [r.val,v.val,b.val] =
      ctx r.val r.val v.val b.val := by
    simp only [op,ok r,ok v,ok b,List.all_cons,List.all_nil]
    rfl
  have clean : (ctx r.val r.val v.val b.val).ok = true := by
    simp only [ctx,T.ok,List.all_cons,List.all_nil,ok r,ok v,ok b]
    rfl
  have edit : op {} "execution_ctx_with_lex"
      [ctx r.val r.val v.val b.val,l.val] = ctx l.val r.val v.val b.val := by
    simp only [op,ok l,clean,List.all_cons,List.all_nil]
    rfl
  rw [← edit,← make]
  exact (F.execution_ctx_with_lex_2
    (F.execution_ctx_intro_same_3 ⟨_,namedList r .lexical hr⟩ ⟨_,value v hv⟩
      ⟨_,boolType _ (named b .bool)⟩) ⟨_,namedList l .lexical hl⟩).property

def RefReady (x : T) : Prop :=
  ∃ (k : Slot "string") (b : Slot "bool"), UTF16 k.val ∧
    ((∃ l : Slot "env_loc", x = .node "ref" [.node "ref_base_type_env_loc" [l.val],k.val,b.val]) ∨
     (∃ v : Slot "value", UTF16 v.val ∧
        x = .node "ref" [.node "ref_base_type_value" [v.val],k.val,b.val]))

theorem reference {x : T} (shape : RefReady x) : Has .t_ref x := by
  obtain ⟨k,b,hk,h⟩ := shape
  have nm := textType _ (named k .string) hk
  have strict := boolType _ (named b .bool)
  rcases h with ⟨l,rfl⟩ | ⟨v,hv,rfl⟩
  · have make : op {} "ref_create_env_loc" [l.val,k.val,b.val] =
        .node "ref" [.node "ref_base_type_env_loc" [l.val],k.val,b.val] := by
      simp only [op,ok l,ok k,ok b,List.all_cons,List.all_nil]
      rfl
    rw [← make]
    exact (F.ref_create_env_loc_3 ⟨_,env l⟩ ⟨_,nm⟩ ⟨_,strict⟩).property
  · have make : op {} "ref_create_value" [v.val,k.val,b.val] =
        .node "ref" [.node "ref_base_type_value" [v.val],k.val,b.val] := by
      simp only [op,ok v,ok k,ok b,List.all_cons,List.all_nil]
      rfl
    rw [← make]
    exact (F.ref_create_value_3 ⟨_,value v hv⟩ ⟨_,nm⟩ ⟨_,strict⟩).property

def CompletionReady (x : T) : Prop :=
  ∃ (k : T) (v : Slot "resvalue") (l : T),
    x = .node "res" [k,v.val,l] ∧ Has .t_restype k ∧ ResultReady v.val ∧ Has .t_label l

theorem completion {x : T} (clean : x.ok = true) (shape : CompletionReady x) :
    Has .t_res x := by
  obtain ⟨k,v,l,rfl,hk,hv,hl⟩ := shape
  simp only [T.ok] at clean
  have make : op {} "res_intro" [k,v.val,l] = .node "res" [k,v.val,l] := by
    simp only [op,clean]
    change T.node "res" [k,asVal v.val,l] = _
    rw [(resultPayload v).asValue]
  rw [← make]
  exact (F.res_intro_3 ⟨_,hk⟩ ⟨_,resultValue v hv⟩ ⟨_,hl⟩).property

end JsProof.JSCert.Restore

#print axioms JsProof.JSCert.Restore.context
#print axioms JsProof.JSCert.Restore.reference
#print axioms JsProof.JSCert.Restore.completion

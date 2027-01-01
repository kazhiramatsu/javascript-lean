import JSourceOwnRule

/-! The repaired relation is total, has a unique state-preserving
    reply, and agrees with the pinned model's ordinary-first rule on
    every well-formed key and every validated layout. The theorem does
    not identify either relation with the source Coq judgment. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Typed Objects Objects.Properties Erasure

open Total Restore

open Values
open JsProof.Test262.StringExotic
open JsProof.Test262.BoxedBrand (Receiver Family freshId State World)


open Typed.Invariant Typed.Invariant.Window Typed.Invariant.Script.Global
open Typed.Invariant.Control Typed.Routing

attribute [local irreducible] JsProof.JSCert.Concrete.op

open Typed.Invariant.Script.StringSteps

variable {cfg : Input} {st : E .t_state} {cx : E .t_execution_ctx}
variable {word str : Text} {locn : T}

open Typed.Total.Heap
variable {l : E .t_object_loc} {o : Object} {c m : T} {out : Getter}

theorem StringOwn.reply_inj {s : T} {d e : Option Descriptor}
    (h : answer s (readDescriptor d) = answer s (readDescriptor e)) : d = e := by
  have same := (pair_args (T.node.inj h).2).2
  cases d <;> cases e <;> cases same <;> rfl

theorem StringOwn.result (layout : StringOwn.Layout st l o c m str) (valid : Text.Valid word)
    (proof : StringOwn.Derives cfg st cx l (HeapReplay.key valid) out) :
    out.val = answer st.val (readDescriptor (StringIndex.own str o (.string word))) := by
  obtain ⟨_,_,_,prior,child,route⟩ := proof
  have found := StringOwn.probe_result layout.ready valid child
  have absent (h : prior.val = getter st.val) : o.own (.string word) = none :=
    StringOwn.reply_inj (e := none) (found.symm.trans h)
  have index := StringOwn.scanner (k := HeapReplay.key valid) (word := word) rfl
  unfold StringIndex.own
  cases route with
  | table d hit =>
    have same := StringOwn.reply_inj (e := some d) (found.symm.trans hit)
    rw [same]
    exact hit
  | changed miss _ stopped =>
    have key := index.symm.trans stopped
    rw [absent miss]
    have no : StringIndex.property str (.string word) = none := by
      rw [StringIndex.property,key]; rfl
    change (F.ret_2 st F.full_descriptor_undef_0).val =
      answer st.val (readDescriptor (StringIndex.property str (.string word)))
    rw [no]
    exact descriptorReturned layout.ready.state missing_node
  | @indexed i s out miss _ seen payload read =>
    have data : s.val = units str :=
      Forced.string_data (by rw [layout.ready.found]; exact layout.contents) payload
    obtain ⟨small,eq⟩ := StringIndex.index_iff.mp (index.symm.trans seen)
    rw [absent miss]
    change out.val = answer st.val (readDescriptor (StringIndex.property str (.string word)))
    rw [StringOwn.read_result layout.ready.state data read,ByteIndex.reply,
      ByteIndex.standard str small,eq]
    rfl

theorem StringOwn.computed (layout : StringOwn.Layout st l o c m str) (valid : Text.Valid word)
    (cfg : Input) (cx : E .t_execution_ctx) :
    (StringOwn.run layout valid).val =
    answer st.val (readDescriptor (StringIndex.own str o (.string word))) :=
  StringOwn.result layout valid (StringOwn.returns layout valid cfg cx)

theorem StringOwn.run_iff (layout : StringOwn.Layout st l o c m str) (valid : Text.Valid word) :
    StringOwn.Derives cfg st cx l (HeapReplay.key valid) out ↔
    out = StringOwn.run layout valid := by
  refine ⟨fun h => Subtype.ext ?_,fun h => h.symm ▸ StringOwn.returns layout valid cfg cx⟩
  exact (StringOwn.result layout valid h).trans (StringOwn.computed layout valid cfg cx).symm

theorem StringOwn.iff (layout : StringOwn.Layout st l o c m str) (valid : Text.Valid word) :
    StringOwn.Derives cfg st cx l (HeapReplay.key valid) out ↔
    out.val = answer st.val (readDescriptor (StringIndex.own str o (.string word))) := by
  refine ⟨StringOwn.result layout valid,fun h => (StringOwn.run_iff layout valid).mpr ?_⟩
  exact Subtype.ext (h.trans (StringOwn.computed layout valid cfg cx).symm)

theorem StringOwn.total (layout : StringOwn.Layout st l o c m str) (valid : Text.Valid word)
    (cfg : Input) (cx : E .t_execution_ctx) (d : Option Descriptor) :
    (∃ out, StringOwn.Derives cfg st cx l (HeapReplay.key valid) out ∧
      out.val = answer st.val (readDescriptor d)) ↔
    StringIndex.own str o (.string word) = d := by
  constructor
  · rintro ⟨out,run,seen⟩
    exact StringOwn.reply_inj ((StringOwn.result layout valid run).symm.trans seen)
  · intro h
    exact ⟨_,StringOwn.returns layout valid cfg cx,
      by rw [StringOwn.computed layout valid cfg cx,h]⟩

theorem StringOwn.deterministic {key : E .t_string} {cfg' : Input}
    {cx' : E .t_execution_ctx} {out' : Getter}
    (a : StringOwn.Derives cfg st cx l key out)
    (b : StringOwn.Derives cfg' st cx' l key out') : out = out' := by
  obtain ⟨table,cls,methods,payload,layout⟩ := a.1
  obtain ⟨word,eq,valid⟩ := a.2.1
  have same : key = HeapReplay.key valid := Subtype.ext eq
  subst key
  exact ((StringOwn.run_iff layout valid).mp a).trans ((StringOwn.run_iff layout valid).mp b).symm

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringOwn.reply_inj
#print axioms JsProof.JSCert.Source.StringOwn.result
#print axioms JsProof.JSCert.Source.StringOwn.computed
#print axioms JsProof.JSCert.Source.StringOwn.run_iff
#print axioms JsProof.JSCert.Source.StringOwn.iff
#print axioms JsProof.JSCert.Source.StringOwn.total
#print axioms JsProof.JSCert.Source.StringOwn.deterministic

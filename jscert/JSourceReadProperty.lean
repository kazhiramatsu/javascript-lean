import JSourceReadProto

/-! Resume the original GetProperty continuation on the corrected
    own answer. When that answer is absent the original rules recurse
    through the actual String and Object prototype records. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4200000
set_option maxRecDepth 19000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding readDescriptor
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script.Global hiding Key
open Typed.Invariant.Control Typed.Routing
open Restore (readDescriptor sampleClass methodEntry)

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : E .t_state} {cx : E .t_execution_ctx}
  {l : E .t_object_loc} {key : E .t_string} {o : Object} {c m t : T}
  {v : Objects.Value} {str word : Text} {r : Getter}
  {out : E .t_out} {d : Option Descriptor}

variable {request : GetRequest} {reply : Getter}

theorem StringGet.Heap.parent (heap : StringGet.Heap st l o str) :
    slot (getObj st.val l.val) "object_proto_" = loc 70 := by
  rw [heap.layout.ready.found]
  change (o.prototype.map loc).getD nullV = _
  rw [heap.safe.parent]
  rfl

theorem StringGet.follow (heap : StringGet.Heap st l o str)
    (licensed : JsProof.Test262.StringExotic.available word = true)
    (run : Execution.Derives cfg (.spec st cx request reply))
    (code : request.val = .node "spec_object_get_prop_3" [l.val,units word,loc 70]) :
    reply.val = getter st.val := by
  obtain ⟨_,next,chosen⟩ := prototype_next run code
  exact lookup_missing heap.state (heap.chain licensed) next chosen

theorem StringGet.continuation (heap : StringGet.Heap st l o str)
    (licensed : d = none → JsProof.Test262.StringExotic.available word = true)
    (run : Execution.Derives cfg (.spec st cx request reply))
    (code : request.val = .node "spec_object_get_prop_2" [l.val,units word,
      answer st.val (readDescriptor d)]) :
    reply.val = answer st.val (readDescriptor d) := by
  cases at_spec_object_get_prop_2 run code (quiet rfl) with
  | red_spec_object_get_prop_2_not_undef =>
    exact (triple (unwrap r837 code).2).2.2
  | red_spec_object_get_prop_2_undef _ t _ ptr k parent _ guard next =>
    obtain ⟨locEq,keyEq,outEq⟩ := triple (unwrap r837 code).2
    obtain ⟨state,desc⟩ := Forced.returned (s:=t.val) (x:=F.full_descriptor_undef_0.val) outEq
    have same : t = st := Subtype.ext state
    subst t
    rw [missing_node] at desc
    cases d with
    | some => cases desc
    | none =>
      have edge : op {} "object_proto" [st.val,ptr.val,parent.val] = yes := guard
      rw [locEq] at edge
      have parentEq := ((proto _ _ _).mp edge).2.trans heap.parent
      apply StringGet.follow heap (licensed rfl) next
      change op {} "spec_object_get_prop_3" [ptr.val,k.val,parent.val] = _
      rw [locEq,keyEq,parentEq]
      exact node_eq r838 (three_ok heap.layout.ready.pointer (text_clean _) (by simp [loc,T.ok]))

theorem StringGet.missing (heap : StringGet.Heap st l o str)
    (name : key.val = units word) (licensed : JsProof.Test262.StringExotic.available word = true)
    (cfg : Input) (cx : E .t_execution_ctx) :
    Execution.Derives cfg (.spec st cx
      (F.spec_object_get_prop_2_3 l key (DataGet.missing st)) (DataGet.missing st)) := by
  refine .red_spec_object_get_prop_2_undef st st cx l key (F.value_object_1 (addressOf 70)) _
    ?_ (.red_spec_object_get_prop_3_not_null st cx l key (addressOf 70) _
      (lookup_exists cfg cx heap.state (heap.chain licensed) name rfl))
  have value : (F.value_object_1 (addressOf 70)).val = loc 70 :=
    ptr_node (x:=loc 70) (by simp [loc,T.ok])
  exact (proto _ _ _).mpr ⟨three_ok heap.state.clean heap.layout.ready.pointer
    (by rw [value];simp [loc,T.ok]),value.trans heap.parent.symm⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringGet.Heap.parent
#print axioms JsProof.JSCert.Source.StringGet.follow
#print axioms JsProof.JSCert.Source.StringGet.continuation
#print axioms JsProof.JSCert.Source.StringGet.missing

import JSourceRefSource

/-! A concrete call context for a boxed String receiver. It uses the
    actual allocation and global lexical chain in the execution heap. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4200000
set_option maxRecDepth 19000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding Value
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script.Global hiding Key
open Typed.Invariant.Control Typed.Routing

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {cx : E .t_execution_ctx} {out : E .t_out}

open JsProof.Test262

open JsProof.Test262.BoxedBrand (freshId)
variable {mode : Bool} {post : E .t_state}

variable {enabled : Bool} {call : Calls BoxedBrand.State} {i : Nat}

variable {word : Text} {st entry : E .t_state} {addr : E .t_object_loc}
  {r : E .t_ref} {a : E .t_resvalue} {v : E .t_value} {key : E .t_string}
  {b : E .t_bool} {e : E .t_ext_expr}

def StringRef.context (j : StringWrite) (mode : Bool) :=
  let b := StringDefine.throwing mode
  let lex := F.execution_ctx_lexical_env_1 (F.execution_ctx_initial_1 b)
  F.execution_ctx_intro_same_3 lex (F.value_object_1 j.ptr) b

theorem StringRef.binding (j : StringWrite) (mode : Bool) :
    (StringRef.context j mode).val =
      ctx rootLex rootLex (Total.Heap.address 1) (flag mode) := by
  let b := StringDefine.throwing mode
  have initialOK := initial_typed_context (StringDefine.mode_eq mode)
  have clean := initialOK.clean initial_typed_state
  have lex : (F.execution_ctx_lexical_env_1 (F.execution_ctx_initial_1 b)).val = rootLex := by
    change op {} "execution_ctx_lexical_env" [(F.execution_ctx_initial_1 b).val] = _
    rw [compute_eq (v:=(F.execution_ctx_initial_1 b).val.atN 0) r188 (single_ok clean) rfl]
    rw [Typed.Invariant.projection (b:=b) (StringDefine.mode_eq mode)]
    rfl
  change op {} "execution_ctx_intro_same"
    [(F.execution_ctx_lexical_env_1 (F.execution_ctx_initial_1 b)).val,
     (F.value_object_1 j.ptr).val,(StringDefine.throwing mode).val] = _
  rw [lex,Property.receiver j.heap.layout.ready.pointer,j.heap.addressEq,StringDefine.mode_eq]
  exact compute_eq r187 (three_ok (initial_chain.clean initial_state) (by simp [Total.Heap.address,loc,T.ok])
    (Branch.boolean_clean _)) rfl

theorem StringRef.object (j : StringWrite) :
    Typed.Invariant.Value j.before.val (Total.Heap.address 1) := by
  apply Typed.Invariant.Value.object
  have found := j.heap.layout.ready.found
  rw [j.heap.addressEq] at found
  refine ⟨_,_,_,found,?_⟩
  have valid := j.heap.layout.ready.valid
  simpa only [record,T.ok,List.all_cons,List.all_nil,Bool.and_true,Bool.true_and,
    Bool.and_eq_true] using valid

theorem StringRef.live (j : StringWrite) (mode : Bool) :
    Typed.Invariant.Context j.before.val (StringRef.context j mode).val := by
  rw [StringRef.binding]
  have chain : Chain j.before.val rootLex := by
    refine ⟨initial_chain.list,initial_chain.unique,initial_chain.last,?_⟩
    rw [j.heap.contents]
    exact initial_chain.live
  exact .mk mode chain chain ⟨[],rfl⟩ (StringRef.object j)

theorem StringRef.receiver (j : StringWrite) (mode : Bool) :
    (F.execution_ctx_this_binding_1 (StringRef.context j mode)).val =
      Total.Heap.address 1 := by
  change op {} "execution_ctx_this_binding" [(StringRef.context j mode).val] = _
  rw [compute_eq (v:=(StringRef.context j mode).val.atN 2) r190
    (single_ok ((StringRef.live j mode).clean j.heap.state)) rfl,StringRef.binding]
  rfl

theorem StringRef.strict (j : StringWrite) (mode : Bool) :
    (F.execution_ctx_strict_1 (StringRef.context j mode)).val = flag mode := by
  change op {} "execution_ctx_strict" [(StringRef.context j mode).val] = _
  rw [compute_eq (v:=(StringRef.context j mode).val.atN 3) r189
    (single_ok ((StringRef.live j mode).clean j.heap.state)) rfl,StringRef.binding]
  rfl

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringRef.binding
#print axioms JsProof.JSCert.Source.StringRef.object
#print axioms JsProof.JSCert.Source.StringRef.live
#print axioms JsProof.JSCert.Source.StringRef.receiver
#print axioms JsProof.JSCert.Source.StringRef.strict

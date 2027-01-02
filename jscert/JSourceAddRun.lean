import JSourceAddStages

/-! Exact success requires both an own miss and a miss through the
    prototype chain. The operation returns an empty completion on
    the unique post-state, without losing the descriptor flags. -/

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

open Typed.Invariant.Script.AddSteps
variable {n : Nat} {expr : E .t_ext_expr} {post : E .t_state}

variable {a : T} {mode w enum conf : Bool} {base : Objects.Value}
  {b : E .t_bool} {val : E .t_value} {own : Getter → Prop}

open JsProof.Test262
variable {prior : E .t_out} {item : E .t_value}

variable {x : Datum}

theorem FreshPut.commit_iff (heap : FreshPut.Room st l o c m word n)
    (valid : Text.Valid word) (clean : b.val.ok = true)
    (selected : ∀ p, own p ↔ p = DataGet.missing st)
    (live : StateOK (heap.ready.put valid (.fresh v)).val) :
    StringAdd.Commit cfg st cx l (HeapReplay.key valid) v b own out ↔
      out = F.out_void_1 (heap.ready.put valid (.fresh v)) := by
  have written := fun z => FreshDefine.when_absent (v:=v) (out:=z) (cx:=cx) (cfg:=cfg)
    heap.ready heap.define heap.extensible valid clean selected
  constructor
  · rintro ⟨edit,run,tail⟩
    have exactEdit := (written edit).mp run
    apply Subtype.ext
    apply Eq.trans _ (void_result live).symm
    apply Property.put_tail live tail
    change op {} "spec_object_put_5" [edit.val] = _
    rw [exactEdit,FreshDefine.success live.clean]
    exact node_eq r849 (single_ok (Property.on_clean live))
  · rintro rfl
    exact ⟨_,(written _).mpr rfl,.red_spec_object_put_5_return st _ cx
      (F.resvalue_value_1 (F.value_prim_1 (F.prim_bool_1 F.true_0)))⟩

theorem StringAdd.result (heap : StringGet.Heap st l o str) (openObj : o.extensible = true)
    (valid : Text.Valid word) (licensed : StringExotic.available word = true)
    (clean : b.val.ok = true) (selected : ∀ p, own p ↔ p = DataGet.missing st) :
    StringAdd.Through cfg st cx l (HeapReplay.key valid) (.primitive x) b own out ↔
      out = F.out_void_1 (heap.layout.ready.put valid (.fresh (.primitive x))) := by
  have step := FreshPut.commit_iff (cfg:=cfg) (cx:=cx) (out:=out) (v:=.primitive x)
    (StringAdd.room heap openObj licensed) valid clean selected (heap.put valid x true true true).state
  exact ⟨fun h => step.mp h.2.2.2.2,fun eq =>
    ⟨has_method heap.state heap.layout.ready.pointer (node_eq (xs:=[]) r359 rfl)
      (node_eq (xs:=[]) r138 rfl) (StringPut.methods heap).put,
      (StringAdd.can_put heap openObj rfl licensed selected).mpr rfl,(selected _).mpr rfl,
      (StringAdd.property heap rfl licensed selected).mpr rfl,step.mpr eq⟩⟩

def StringAdd.Run (cfg : Input) (st : E .t_state) (cx : E .t_execution_ctx)
    (l : E .t_object_loc) (key : E .t_string) (x : Datum) (mode : Bool)
    (out : E .t_out) : Prop :=
  StringAdd.Through cfg st cx l key (.primitive x) (StringDefine.throwing mode)
    (StringOwn.Derives cfg st cx l key) out

theorem StringAdd.run_iff (heap : StringGet.Heap st l o str) (openObj : o.extensible = true)
    (valid : Text.Valid word) (licensed : StringExotic.available word = true) :
    StringAdd.Run cfg st cx l (HeapReplay.key valid) x mode out ↔
      StringIndex.own str o (.string word) = none ∧
      out = F.out_void_1 (heap.layout.ready.put valid (.fresh (.primitive x))) := by
  constructor
  · intro run
    have absent := (StringOwn.total heap.layout valid cfg cx none).mp
      ⟨_,run.2.2.1,(DataGet.empty heap.layout.ready.state).2⟩
    exact ⟨absent,(StringAdd.result heap openObj valid licensed (StringDefine.clean mode)
      (fun _ => StringDefine.query_iff heap valid absent)).mp run⟩
  · rintro ⟨absent,eq⟩
    exact (StringAdd.result heap openObj valid licensed (StringDefine.clean mode)
      (fun _ => StringDefine.query_iff heap valid absent)).mpr eq

theorem StringAdd.void_post (ok : StateOK st.val) (same : F.out_void_1 post = F.out_void_1 st) :
    post = st := by
  have eq := (congrArg Subtype.val same).trans (void_result ok)
  change op {} "out_void" [post.val] = _ at eq
  have raw : op {} "out_void" [post.val] = normalOut post.val emptyRV :=
    compute_eq r380 (node_inputs eq) rfl
  exact Subtype.ext (pair_args (T.node.inj (raw.symm.trans eq)).2).1

theorem StringAdd.fresh (heap : StringGet.Heap st l o str) (openObj : o.extensible = true)
    (valid : Text.Valid word) (licensed : StringExotic.available word = true) :
    StringAdd.Run cfg st cx l (HeapReplay.key valid) x mode (F.out_void_1 post) ↔
      StringDefine.Fresh cfg st cx l (HeapReplay.key valid) (.primitive x)
        (StringDefine.throwing mode) post := by
  rw [StringAdd.run_iff heap openObj valid licensed,
    StringDefine.fresh_iff heap openObj valid (StringDefine.clean mode) licensed]
  exact and_congr_right fun _ => ⟨StringAdd.void_post (heap.put valid x true true true).state,
    fun h => congrArg F.out_void_1 h⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.FreshPut.commit_iff
#print axioms JsProof.JSCert.Source.StringAdd.result
#print axioms JsProof.JSCert.Source.StringAdd.run_iff
#print axioms JsProof.JSCert.Source.StringAdd.void_post
#print axioms JsProof.JSCert.Source.StringAdd.fresh

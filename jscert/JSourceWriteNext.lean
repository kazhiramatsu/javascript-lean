import JSourceWriteSet

/-! Compose a normal write with an arbitrary licensed read on the
    actual final state. A strict failed assignment cannot have this
    continuation. A non-strict failure keeps both states untouched. -/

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

variable {cfg : Input} {cx : E .t_execution_ctx} {out : E .t_out}

open JsProof.Test262
open JsProof.Test262.StringExotic (Setup Assertion Subscript Program)
open JsProof.Test262.BoxedBrand (Receiver Family freshId World State)
variable {mode : Bool} {post : E .t_state}

variable {enabled : Bool} {call : Calls BoxedBrand.State} {old : Descriptor} {i : Nat}


def StringWrite.after (j : StringWrite) (enabled : Bool) :=
  if enabled then j.commit else j.before

theorem StringWrite.layout (j : StringWrite) (enabled : Bool) :
    StringGet.Heap (j.after enabled) j.ptr (StringGet.table (j.setup enabled)) j.text := by
  cases enabled
  · exact j.heap
  · exact j.heap.put j.name j.value true true true

theorem StringWrite.unchanged (j : StringWrite) :
    j.world false = StringExotic.heap j.text ∧ j.after false = j.before := ⟨rfl,rfl⟩

theorem StringWrite.normal_iff (j : StringWrite) :
    (j.reply mode enabled).val = normalOut post.val emptyRV ↔
      (enabled = true ∨ mode = false) ∧ post = j.after enabled := by
  cases enabled with
  | true =>
    have normal := void_result (j.layout true).state
    change (F.out_void_1 (j.after true)).val = _ ↔ _
    rw [normal,and_iff_right (Or.inl rfl)]
    exact ⟨fun eq => Subtype.ext (pair_args (T.node.inj eq.symm).2).1,fun eq => eq ▸ rfl⟩
  | false =>
    cases mode with
    | false =>
      change (F.out_void_1 j.before).val = _ ↔ _
      rw [void_result j.heap.state,and_iff_right (Or.inr rfl)]
      exact ⟨fun eq => Subtype.ext (pair_args (T.node.inj eq.symm).2).1,fun eq => eq ▸ rfl⟩
    | true =>
      refine ⟨fun eq => ?_,fun pair => by rcases pair.1 with h | h <;> cases h⟩
      have conflict := eq.symm.trans (StringReject.strict j.heap)
      have tag := congrArg (fun t => ((t.atN 1).atN 0).tag) conflict
      change ("restype_normal" : String) = "restype_throw" at tag
      contradiction

theorem StringWrite.next (j : StringWrite) (run : j.Run cfg cx mode enabled out)
    (ok : out.val = normalOut post.val emptyRV) {word : Text}
    (name : Text.Valid word) (licensed : StringExotic.available word = true) :
    (enabled = true ∨ mode = false) ∧ post = j.after enabled ∧
    ∃ x, (∀ call : Calls BoxedBrand.State, ∀ receiver : Objects.Value, ∀ outcome,
      Get call (j.world enabled) freshId (.string word) receiver 3 outcome ↔
        outcome = (.normal (.primitive x),j.world enabled)) ∧
    ∀ result, StringGet.Call cfg (.expr post cx (F.spec_object_get_2 j.ptr
      (HeapReplay.key name)) result) ↔ result.val = normalOut post.val (.val (.primitive x)) := by
  have result := (j.run_iff.mp run).2
  rw [result,j.normal_iff] at ok
  refine ⟨ok.1,ok.2,?_⟩
  rw [ok.2]
  exact StringGet.all_results (p:=j.setup enabled) (StringReject.created j.valid j.size)
    (j.layout enabled) name (fun _ => licensed) cfg cx

theorem StringWrite.strict_failure (j : StringWrite)
    (run : j.Run cfg cx true false out) (call : Calls BoxedBrand.State) :
    strictSet call (StringExotic.heap j.text) freshId (.string j.word) (.primitive j.value)
      (.object freshId) 3 = some (.typeError,StringExotic.heap j.text) ∧
    out.val = done (TypeErrorBox.outHeap j.before 2) (Concrete.result "throw" (Total.Heap.address 2)) ∧
    ∀ post, out.val ≠ normalOut post emptyRV := by
  obtain ⟨set,eq⟩ := (j.strict_iff call).mp run
  have thrown := (congrArg Subtype.val eq).trans (StringReject.strict j.heap)
  refine ⟨set,thrown,?_⟩
  intro post normal
  have tag := congrArg (fun t => ((t.atN 1).atN 0).tag) (normal.symm.trans thrown)
  change ("restype_normal" : String) = "restype_throw" at tag
  contradiction

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringWrite.layout
#print axioms JsProof.JSCert.Source.StringWrite.unchanged
#print axioms JsProof.JSCert.Source.StringWrite.normal_iff
#print axioms JsProof.JSCert.Source.StringWrite.next
#print axioms JsProof.JSCert.Source.StringWrite.strict_failure

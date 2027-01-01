import JSourceNamedTarget

/-! Allocating a boxed String and installing its length preserve
    the initial global table. Root edits leave the object and its
    prototype records in place. -/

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

open Typed.Invariant.Control Script
variable {cfg : Input} {st post : E .t_state} {mode w e c : Bool}
  {name word : Text} {v : Objects.Value} {i : Nat}

open Restore (sampleClass)
variable {l : E .t_object_loc} {o : Objects.Object} {str : Text}

theorem Named.table_before (h : StringGet.Heap st l o str) : Property.Table st := by
  have root : getObj st.val Property.root.val = getObj initial (loc 21) := h.builtin (by decide)
  have chain : Chain st.val rootLex := by
    refine ⟨initial_chain.list,initial_chain.unique,initial_chain.last,?_⟩
    rw [h.contents]
    exact initial_chain.live
  have context : Typed.Invariant.Context st.val Property.caller.val := by
    rw [Property.caller,Global.entry,Typed.Invariant.projection (b:=Branch.bit false) (v:=false) rfl]
    exact .mk false chain chain ⟨[],rfl⟩ (.object (by
      rw [h.builtin (by decide : 21 < capacity)]
      exact initial_state.builtin (by decide)))
  refine ⟨h.state,context,fun k => congrArg (fun t => slot t k) root,h.builtin (by decide),?_⟩
  have missing := Property.Table.start.absent
  rw [state_projection] at missing
  unfold Property.readOwn at *
  rw [root]
  exact missing

theorem Named.table_after (h : Property.Table st)
    (step : Property.Frame st post l word) (ptr : l.val = Total.Heap.address 1) :
    Property.Table post := by
  have other : getObj post.val Property.root.val = getObj st.val Property.root.val :=
    step.elsewhere _ (by rw [ptr]; exact address_not_initial (by decide : 21 < capacity) 1)
  refine ⟨step.state,h.context.later step.later,fun k => ?_,?_,?_⟩
  · rw [other,h.slots]
  · rw [step.elsewhere _ (by rw [ptr]; exact address_not_initial (by decide : 61 < capacity) 1)]
    exact h.proto
  · rw [Property.readOwn,other]
    exact h.absent

theorem Named.still (h : Named st name v w e c)
    (step : Property.Frame st post l word) (ptr : l.val = Total.Heap.address 1) :
    Named post name v w e c := by
  refine ⟨Named.table_after h.table step ptr,h.text,h.value.later step.later,?_⟩
  rw [Property.readOwn,step.elsewhere _ (by
    rw [ptr]; exact address_not_initial (by decide : 21 < capacity) 1)]
  exact h.field

theorem Named.keep (h : StringOwn.Layout st l o sampleClass.val (StringReplay.methods str) str)
    (ptr : l.val = Total.Heap.address 1) (step : Property.Frame st post Property.root name) :
    StringOwn.Layout post l o sampleClass.val (StringReplay.methods str) str := by
  obtain ⟨_,a⟩ := step.state.allocation
  refine ⟨⟨step.state.clean,?_,h.ready.pointer,?_,h.ready.valid⟩,h.method,h.contents,h.text,h.bound⟩
  · obtain ⟨o,e,shape⟩ := a.layout
    rw [shape]
    exact Nat.zero_lt_succ _
  · rw [step.elsewhere _ (by rw [ptr]; exact address_not_initial (by decide : 21 < capacity) 1 |>.symm)]
    exact h.ready.found

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Named.table_before
#print axioms JsProof.JSCert.Source.Named.table_after
#print axioms JsProof.JSCert.Source.Named.still
#print axioms JsProof.JSCert.Source.Named.keep

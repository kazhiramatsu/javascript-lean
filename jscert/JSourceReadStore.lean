import JSourceReadLive

/-! Establish the physical form of the post-allocation state. Both
    length installation and the optional ordinary write update only
    the new location. All preallocated objects are preserved. -/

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

theorem StringGet.replace (m k a b : T) :
    putKey (putKey m k a) k b = putKey m k b := by
  have self : (k == k) = true := (T.beq_iff _ _).mpr rfl
  let keep : T → Bool := fun p => p.atN 0 != k
  have twice : List.filter keep (List.filter keep m.args) = List.filter keep m.args := by
    rw [List.filter_filter]
    simp only [Bool.and_self]
  change ls (pair k b :: List.filter keep (pair k a :: List.filter keep m.args)) =
    ls (pair k b :: List.filter keep m.args)
  have drop : ¬ keep (pair k a) = true := by
    change ¬ (k != k) = true
    simp [bne,self]
  rw [List.filter_cons_of_neg drop,twice]

theorem StringGet.overwrite (a b : T) :
    store (insertObject initial 1 a) (Total.Heap.address 1) b = insertObject initial 1 b := by
  let entries := initial.atN 0
  let env := initial.atN 1
  change frame (putKey (putKey entries (Total.Heap.address 1) a) (Total.Heap.address 1) b) env 2 =
    frame (putKey entries (Total.Heap.address 1) b) env 2
  rw [StringGet.replace]

structure StringGet.Heap (st : E .t_state) (l : E .t_object_loc) (o : Object) (str : Text) :
    Prop where
  layout : StringOwn.Layout st l o sampleClass.val (StringReplay.methods str) str
  safe : StringGet.Safe o
  addressEq : l.val = Total.Heap.address 1
  contents : st.val = insertObject initial 1 (StringGet.cell o str)

theorem StringGet.allocate (valid : Text.Valid str) (size : str.length ≤ Arrays.maxLength) :
    StringGet.Heap (StringBox.final valid) (StringBox.pointer valid)
      (StringIndex.base (some 70) str) str := by
  refine ⟨StringBox.layout valid size,StringGet.base _,rfl,?_⟩
  exact StringGet.overwrite (StringBox.cell str) _

theorem StringGet.Heap.put (heap : StringGet.Heap st l o str)
    (valid : Text.Valid word) (x : Datum) (w e f : Bool) :
    let desc := Descriptor.data (.primitive x) w e f
    StringGet.Heap (heap.layout.ready.put valid desc) l (o.put (.string word) desc) str := by
  intro desc
  refine ⟨⟨heap.layout.ready.afterPut valid desc,heap.layout.method,heap.layout.contents,
    heap.layout.text,heap.layout.bound⟩,heap.safe.put _ _ _ _ _,heap.addressEq,?_⟩
  change store st.val l.val (StringGet.cell _ _) = _
  rw [heap.contents,heap.addressEq,StringGet.overwrite]

theorem StringGet.Heap.state (heap : StringGet.Heap st l o str) : StateOK st.val :=
  heap.contents.symm ▸ heap.safe.insert str

theorem StringGet.Heap.builtin (heap : StringGet.Heap st l o str)
    {i : Nat} (small : i < capacity) :
    getObj st.val (loc i) = getObj initial (loc i) := by
  rw [heap.contents]
  exact getKey_other allocation_start.objects.1 (address_not_initial small 1) (StringGet.cell o str) _

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringGet.replace
#print axioms JsProof.JSCert.Source.StringGet.overwrite
#print axioms JsProof.JSCert.Source.StringGet.allocate
#print axioms JsProof.JSCert.Source.StringGet.Heap.put
#print axioms JsProof.JSCert.Source.StringGet.Heap.state
#print axioms JsProof.JSCert.Source.StringGet.Heap.builtin

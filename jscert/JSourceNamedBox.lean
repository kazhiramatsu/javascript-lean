import JSourceNamedOpen

/-! Installing a global alias for the allocated string by an actual
    property definition. This is a setup operation, distinct from
    declaration instantiation in a Script. -/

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
variable {p : StringAccess} {o : Objects.Object}

structure Named.Box (p : StringAccess) (st : E .t_state) (name : Text) (c : Bool)
    (o : Objects.Object) : Prop where
  root : Named st name (.object 65537) true true c
  layout : StringOwn.Layout st p.job.ptr o sampleClass.val (StringReplay.methods p.job.text) p.job.text
  prototype : getObj st.val (loc 70) = getObj initial (loc 70)
  parent : o.prototype = some 70
  openObj : o.extensible = true

def Named.tableOf (p : StringAccess) := Objects.StringIndex.base (some 70) p.job.text

theorem Named.allocate (p : StringAccess) (valid : Text.Representable name)
    (allowed : Property.admits name = true) (configurable : Bool) :
    ∃ st, Named.Box p st name configurable (Named.tableOf p) ∧
      Property.Frame p.job.before st Property.root name ∧
      Named.install p.job.before st valid.1 (.object 65537) configurable := by
  have miss : Property.readOwn p.job.before.val Property.root.val (.string name) = none := by
    rw [Property.readOwn,show getObj p.job.before.val Property.root.val =
      getObj initial (loc 21) from p.job.heap.builtin (by decide)]
    exact (Property.admitted.mp allowed).2.1
  have live : Typed.Invariant.Value p.job.before.val (.val (.object 65537)) :=
    StringRef.object p.job
  obtain ⟨post,root,step,install⟩ := Named.establish
    (Named.table_before p.job.heap) valid allowed miss live configurable
  refine ⟨post,⟨root,Named.keep p.job.heap.layout p.job.heap.addressEq step,?_,rfl,rfl⟩,step,install⟩
  rw [step.elsewhere _ (show loc 70 ≠ Property.root.val from fun eq => by cases eq)]
  exact p.job.heap.builtin (by decide)

theorem Named.Box.chain (h : Named.Box p st name c o) :
    Global.ChainMiss st.val p.job.word (loc 70) := by
  obtain ⟨one,first⟩ := StringGet.vacant (s:=st.val) (i:=70) (parent:=loc 61) p.job.licensed
    (by rw [h.prototype]; exact StringGet.stringProto)
  obtain ⟨two,second⟩ := StringGet.vacant (s:=st.val) (i:=61) (parent:=nullV) p.job.licensed
    (by rw [h.root.table.proto]; exact StringGet.objectProto)
  exact .next one first (.root two second)

def Named.Box.next (h : Named.Box p st name c o) :=
  h.layout.ready.put p.job.name (.fresh (.primitive p.job.value))

def Named.written (p : StringAccess) (o : Objects.Object) :=
  o.put (.string p.job.word) (.fresh (.primitive p.job.value))

theorem Named.Box.edit (h : Named.Box p st name c o) (project : Projects (Execution.Derives cfg)) :
    Property.Frame st h.next p.job.ptr p.job.word := by
  have eval := Local.evaluated h.root.table.state (h.root.context false) project (.literal p.literal)
  exact Property.Frame.data h.layout.ready p.job.name h.root.table.state eval.result

theorem Named.Box.changed (h : Named.Box p st name c o) (project : Projects (Execution.Derives cfg)) :
    Named.Box p h.next name c (Named.written p o) := by
  have step := h.edit project
  refine ⟨h.root.still step rfl,⟨h.layout.ready.afterPut p.job.name (.fresh (.primitive p.job.value)),
    h.layout.method,h.layout.contents,h.layout.text,h.layout.bound⟩,?_,h.parent,h.openObj⟩
  rw [step.elsewhere _ (address_not_initial (by decide : 70 < capacity) 1)]
  exact h.prototype

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Named.allocate
#print axioms JsProof.JSCert.Source.Named.Box.chain
#print axioms JsProof.JSCert.Source.Named.Box.edit
#print axioms JsProof.JSCert.Source.Named.Box.changed

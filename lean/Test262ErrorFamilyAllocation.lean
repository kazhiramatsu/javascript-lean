import Test262ErrorFamily

/-!
The graph and every allocation have a fixed operational meaning. A
message is defined as its own data property, so inherited values and
their attributes do not govern the definition. No option object exists.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ErrorFamily
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
theorem graph (f : Family) :
    initial.node f.ctor = some f.constructorObject ∧
    initial.node f.proto = some f.prototypeObject ∧
    initialRole f.ctor = .base f ∧ initialRole f.proto = .prototype ∧
    f.constructorObject.own (key "prototype") =
      some (.data (.object f.proto) false false false) ∧
    f.prototypeObject.own (key "constructor") =
      some (.data (.object f.ctor) true false true) ∧
    f.prototypeObject.own (key "message") = some (.data (str "") true false true) ∧
    f.prototypeObject.own (key "name") = some (.data (str f.name) true false true) := by
  cases f <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem prototype_brand (f : Family) (helper : Helpers) :
    World.objectString {helpers := helper} f.proto = str "[object Object]" := by
  cases f <;> rfl

theorem fresh_role (h : World) (r : Role) (o : Object) :
    (h.fresh r o).2.role (h.fresh r o).1 = r := by
  change resolveRole h.heap.nodes.length ((h.heap.nodes.length,r)::h.slots) = r
  rw [resolveRole,ite_eq_left rfl]

theorem fresh_other (h : World) (r : Role) (o : Object) {j}
    (ne : j ≠ (h.fresh r o).1) : (h.fresh r o).2.role j = h.role j := by
  change resolveRole j ((h.heap.nodes.length,r)::h.slots) = resolveRole j h.slots
  change j ≠ h.heap.nodes.length at ne
  rw [resolveRole,ite_eq_right ne]

theorem message_field (p : ObjectId) (m : Message) :
    (errorObject p m).own (key "message") =
      m.value.map (fun t => .data (.primitive (.text t)) true false true) := by
  cases m <;> rfl

theorem message_defines (p : ObjectId) (t : Text) :
    errorObject p (.given t) = (errorObject p .absent).put (key "message")
      (.data (.primitive (.text t)) true false true) := rfl

theorem built (h : World) (p : ObjectId) (m : Message) :
    let (v,t) := h.build p m
    ∃ i, v = .object i ∧ h.heap.node i = none ∧
      t.heap.node i = some (errorObject p m) ∧ t.role i = .instanceData ∧
      t.objectString i = str "[object Error]" := by
  let q := h.fresh .instanceData (errorObject p m)
  have brand : q.2.role q.1 = .instanceData := fresh_role h _ _
  refine ⟨q.1,rfl,Heap.allocate_fresh h.heap (errorObject p m),Heap.node_allocate h.heap (errorObject p m),brand,?_⟩
  change q.2.objectString q.1 = _
  rw [World.objectString,brand]
  rfl

theorem different_instances (h : World) (p q : ObjectId) (m n : Message) :
    let (x,t) := h.build p m
    let (y,_) := t.build q n
    x ≠ y := by
  obtain ⟨i,first,_,here,_⟩ := built h p m
  obtain ⟨j,second,absent,_⟩ := built (h.build p m).2 q n
  change (h.build p m).1 ≠ ((h.build p m).2.build q n).1
  intro eq
  have diff := GeneratorMeta.different_nodes here absent
  have same : Objects.Value.object i = .object j := first.symm.trans (eq.trans second)
  cases same
  exact diff rfl

theorem given_read (h : World) (p : ObjectId) (m : Text) (call : Calls Unit) :
    let (v,t) := h.build p (.given m)
    ∃ i, v = .object i ∧ Get call t.heap i (key "message") v 1
      (.normal (.primitive (.text m)),t.heap) := by
  obtain ⟨i,eq,_,found,_⟩ := built h p (.given m)
  have own : (errorObject p (.given m)).own (key "message") =
      some (.data (.primitive (.text m)) true false true) := message_field p (.given m)
  exact ⟨i,eq,_,.own found own,.data⟩

theorem inherited_read (h : World) (m : Message) (missing : m.value = none)
    (call : Calls Unit) {p o value w e c}
    (proto : h.heap.node p = some o)
    (field : o.own (key "message") = some (.data value w e c)) :
    let (v,t) := h.build p m
    ∃ i, v = .object i ∧ Get call t.heap i (key "message") v 2
      (.normal value,t.heap) := by
  obtain ⟨i,eq,_,found,_⟩ := built h p m
  have noneHere := message_field p m
  rw [missing] at noneHere
  exact ⟨i,eq,_,.parent found noneHere rfl
    (.own (Heap.allocate_preserves proto (errorObject p m)) field),.data⟩

theorem direct_builtin (helper : Helpers) (f : Family) (m : Message) (b : Bool) :
    let h : World := {helpers := helper}
    h.invoke f.name b m = some (h.build f.proto m) := by
  cases f <;> rfl

theorem call_matches_new (helper : Helpers) (f : Family) (m : Message) :
    let h : World := {helpers := helper}
    h.invoke f.name false m = h.invoke f.name true m :=
  (direct_builtin helper f m false).trans (direct_builtin helper f m true).symm
end JsProof.Test262.ErrorFamily

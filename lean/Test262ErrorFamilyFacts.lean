import Test262ErrorFamilyAllocation

/-!
Construction passes the original newTarget through a derived constructor.
The derived links are different fresh objects, and prototype edits have
an ordinary Set derivation with the prototype itself as the receiver.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ErrorFamily
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
theorem subclass_graph (h : World) (x : String) (f : Family) (p : ObjectId) :
    let (i,t) := h.subclass x f p
    ∃ j, j ≠ i ∧ h.heap.node j = none ∧ h.heap.node i = none ∧
      t.heap.node j = some (childObject p i) ∧
      t.heap.node i = some (GeneratorMeta.fn f.ctor x 0 [GeneratorMeta.link j false]) ∧
      t.role j = .childProto ∧ t.role i = .derived f := by
  let proto := childObject p (h.heap.nodes.length + 1)
  let q := h.fresh .childProto proto
  let fn := GeneratorMeta.fn f.ctor x 0 [GeneratorMeta.link q.1 false]
  let r := q.2.fresh (.derived f) fn
  have atProto : q.2.heap.node q.1 = some proto := Heap.node_allocate h.heap proto
  have diff : q.1 ≠ r.1 := Nat.ne_of_lt (Heap.node_lt atProto)
  have absent : h.heap.node r.1 = none := by
    cases first : h.heap.node r.1 with
    | none => rfl
    | some old =>
      have impossible : q.2.heap.node r.1 = some old := Heap.allocate_preserves first proto
      have miss : q.2.heap.node r.1 = none := Heap.allocate_fresh q.2.heap fn
      rw [miss] at impossible
      cases impossible
  refine ⟨q.1,diff,Heap.allocate_fresh h.heap proto,absent,?_,
    Heap.node_allocate q.2.heap fn,?_,fresh_role q.2 _ _⟩
  · have pos : r.1 = h.heap.nodes.length + 1 := by
      change (h.heap.nodes ++ [proto]).length = _
      rw [List.length_append]
      rfl
    change r.2.heap.node q.1 = some (childObject p r.1)
    rw [pos]
    exact Heap.allocate_preserves atProto fn
  · exact (fresh_other q.2 (.derived f) fn diff).trans (fresh_role h _ _)

theorem proto_get {h : World} {i p} (found : h.proto i = some p) (call : Calls Unit) :
    Get call h.heap i (key "prototype") (.object i) 12 (.normal (.object p),h.heap) := by
  rw [World.proto] at found
  obtain ⟨v,seen,found⟩ := unpack found
  cases v with
  | primitive | symbol => cases found
  | object => cases found; exact data_get seen call

def Delegates (h : World) (i : ObjectId) (b : Bool) (f : Family) : Prop :=
  h.role i = .base f ∨ (b = true ∧ h.role i = .derived f ∧
    ∃ o, h.heap.node i = some o ∧ o.prototype = some f.ctor)

theorem parent_equal {p : Option ObjectId} {i : ObjectId} (hit : (p == some i) = true) :
    p = some i := by
  cases p with
  | none => cases hit
  | some j => exact congrArg some (Nat.eq_of_beq_eq_true hit)

theorem delegates {h : World} {i b f} (ok : h.target i b = some f) :
    Delegates h i b f := by
  rw [World.target] at ok
  cases role : h.role i <;> rw [role] at ok
  case base => cases ok; exact .inl role
  case derived g =>
    obtain ⟨_,construct,ok⟩ := unpack ok
    obtain ⟨o,node,ok⟩ := unpack ok
    obtain ⟨_,parent,ok⟩ := unpack ok
    cases ok
    exact .inr ⟨guarded construct,role,o,node,parent_equal (guarded parent)⟩
  all_goals cases ok

theorem invokes {h : World} {x b m v t} (ok : h.invoke x b m = some (v,t)) :
    ∃ i f p, h.read x = some (.object i) ∧ Delegates h i b f ∧
      (∀ call, Get call h.heap i (key "prototype") (.object i) 12
        (.normal (.object p),h.heap)) ∧
      h.build p m = (v,t) := by
  rw [World.invoke] at ok
  obtain ⟨r,read,ok⟩ := unpack ok
  cases r with
  | primitive | symbol => cases ok
  | object i =>
    obtain ⟨f,parent,ok⟩ := unpack ok
    obtain ⟨p,found,ok⟩ := unpack ok
    exact ⟨i,f,p,read,delegates parent,proto_get found,Option.some.inj ok⟩

theorem customized {h : World} {x v t} (ok : h.customize x v = some t) :
    ∃ i p f, h.read x = some (.object i) ∧ h.role i = .derived f ∧
      h.proto i = some p ∧ h.role p = .childProto ∧
      Set GeneratorMeta.poisonCall h.heap p (key "message")
        (.primitive (.text v)) (.object p) 12 (.normal true,t.heap) ∧
      t = {h with heap := t.heap} := by
  rw [World.customize] at ok
  obtain ⟨r,read,ok⟩ := unpack ok
  cases r with
  | primitive | symbol => cases ok
  | object i =>
    dsimp only at ok
    cases role : h.role i <;> rw [role] at ok
    case derived f =>
      obtain ⟨p,found,ok⟩ := unpack ok
      cases proto : h.role p <;> rw [proto] at ok
      case childProto =>
        obtain ⟨⟨r,u⟩,write,ok⟩ := unpack ok
        cases r with
        | typeError | throwValue => cases ok
        | normal b =>
          cases b <;> cases ok
          exact ⟨i,p,f,read,role,found,proto,set_iff.mpr write,rfl⟩
      all_goals cases ok
    all_goals cases ok

theorem test_ctor {h : World} {i answer} (hit : h.testCtor i = some answer) :
    h.helpers = .ctor ∧ (h.role i).constructible = true ∧
    (∃ p, h.proto i = some p) ∧ answer = true ∧
    Constructors.HelperReturns .ordinary answer := by
  rw [World.testCtor] at hit
  obtain ⟨_,has,hit⟩ := unpack hit
  obtain ⟨_,ctor,hit⟩ := unpack hit
  obtain ⟨p,found,hit⟩ := unpack hit
  cases hit
  exact ⟨eq_of_beq (guarded has),guarded ctor,⟨p,found⟩,rfl,.constructed rfl⟩
end JsProof.Test262.ErrorFamily

import Test262GeneratorMeta

/-!
Prototype selection and fresh identity lemmas. A successful lookup
exhibits an ordinary Get at the original receiver. Positive and negative
instanceof outcomes both have a complete derivation for the chosen
chain (or its prefix through the first hit).
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorMeta
open Values Objects

theorem data_get {h : World} {i k v} (hit : h.data i k = some v) (call : Calls Unit) :
    Get call h.heap i k (.object i) 12 (.normal v,h.heap) := by
  rw [World.data] at hit
  obtain ⟨result,found,hit⟩ := unpack hit
  cases result with
  | none => cases hit
  | some r =>
    obtain ⟨owner,d⟩ := r
    cases d with
    | accessor => cases hit
    | data =>
      cases hit
      exact ⟨_,search_iff.mpr found,.data⟩

inductive Chain (h : Store) (target : ObjectId) : ObjectId → Nat → Bool → Prop where
  | miss : h.node i = some o → o.prototype = none → Chain h target i (n+1) false
  | found : h.node i = some o → o.prototype = some target → Chain h target i (n+1) true
  | step : h.node i = some o → o.prototype = some j → target ≠ j →
    Chain h target j n result → Chain h target i (n+1) result

theorem ancestor_iff {h target i n b} :
    ancestor h target i n = some b ↔ Chain h target i n b := by
  constructor
  · intro ok
    induction n generalizing i with
    | zero => cases ok
    | succ n ih =>
      rw [ancestor] at ok
      obtain ⟨o,node,ok⟩ := unpack ok
      cases parent : o.prototype with
      | none => rw [parent] at ok; cases ok; exact .miss node parent
      | some j =>
        rw [parent] at ok
        change (if target = j then some true else ancestor h target j n) = some b at ok
        by_cases same : target = j
        · subst j
          rw [ite_eq_left rfl] at ok
          cases ok
          exact .found node parent
        · rw [ite_eq_right same] at ok
          exact .step node parent same (ih ok)
  · intro tr
    induction tr with
    | miss node parent =>
      rw [ancestor]
      refine repack node ?_
      rw [parent]; rfl
    | @found i o n node parent =>
      rw [ancestor]
      refine repack node ?_
      rw [parent]
      change (if target = target then some true else ancestor h target target n) = some true
      rw [ite_eq_left rfl]
    | @step i o j n result node parent diff _ ih =>
      rw [ancestor]
      refine repack node ?_
      rw [parent]
      change (if target = j then some true else ancestor h target j n) = some result
      rw [ite_eq_right diff]
      exact ih

theorem Chain.unique {h target i n a b} (left : Chain h target i n a)
    (right : Chain h target i n b) : a = b :=
  Option.some.inj ((ancestor_iff.mpr left).symm.trans (ancestor_iff.mpr right))

theorem fresh_role (h : World) (r : Role) (o : Object) :
    (h.fresh r o).2.role (h.fresh r o).1 = r := by
  change slot h.heap.nodes.length ((h.heap.nodes.length,r)::h.slots) = r
  rw [slot,ite_eq_left rfl]

theorem fresh_other (h : World) (r : Role) (o : Object) {j}
    (ne : j ≠ (h.fresh r o).1) : (h.fresh r o).2.role j = h.role j := by
  change slot j ((h.heap.nodes.length,r)::h.slots) = slot j h.slots
  change j ≠ h.heap.nodes.length at ne
  rw [slot,ite_eq_right ne]

theorem generated (h : World) (x : String) (code : Code) :
    let (i,t) := h.generator x code
    ∃ p, p ≠ i ∧ h.heap.node p = none ∧ h.heap.node i = none ∧
      t.heap.node p = some prototypeObject ∧
      t.heap.node i = some (generatorObject p x code) ∧
      t.role p = .instanceProto ∧ t.role i = .generator code := by
  let q := h.fresh .instanceProto prototypeObject
  let o := generatorObject q.1 x code
  let r := q.2.fresh (.generator code) o
  have atProto : q.2.heap.node q.1 = some prototypeObject :=
    Heap.node_allocate h.heap prototypeObject
  have diff : q.1 ≠ r.1 := Nat.ne_of_lt (Heap.node_lt atProto)
  have absent : h.heap.node r.1 = none := by
    cases first : h.heap.node r.1 with
    | none => rfl
    | some old =>
      have impossible : q.2.heap.node r.1 = some old := Heap.allocate_preserves first prototypeObject
      have miss : q.2.heap.node r.1 = none := Heap.allocate_fresh q.2.heap o
      rw [miss] at impossible
      cases impossible
  refine ⟨q.1,diff,Heap.allocate_fresh h.heap prototypeObject,absent,
    Heap.allocate_preserves atProto o,Heap.node_allocate q.2.heap o,?_,fresh_role q.2 _ _⟩
  exact (fresh_other q.2 (.generator code) o diff).trans (fresh_role h _ _)

theorem generator_slot (p x c) :
    (generatorObject p x c).own (key "prototype") = some (.data (.object p) true false false) := rfl

theorem generator_no_backlink :
    prototypeObject.own (key "constructor") = none ∧
    prototypeObject.prototype = some generatorProto ∧
    prototypeObject.properties = [] := ⟨rfl,rfl,rfl⟩

theorem different_nodes {h : Store} {i j obj} (present : h.node i = some obj)
    (missing : h.node j = none) : i ≠ j := by
  intro eq
  subst j
  rw [present] at missing
  cases missing

theorem generated_distinct (h : World) (x y : String) (a b : Code) :
    let (f,t) := h.generator x a
    let (g,_) := t.generator y b
    f ≠ g ∧ ∃ p q, p ≠ q ∧
      t.heap.node p = some prototypeObject ∧ t.heap.node q = none := by
  obtain ⟨p,_,_,_,first,fnNode,_,_⟩ := generated h x a
  obtain ⟨q,_,fresh,other,_,_,_,_⟩ := generated (h.generator x a).2 y b
  exact ⟨different_nodes fnNode other,p,q,different_nodes first fresh,first,fresh⟩

theorem installed {h : World} {f d t} (ok : h.change f d = some t) :
    (∀ call, Set call h.heap f (key "prototype") (.primitive d) (.object f) 1
      (.normal true,t.heap)) ∧
    t.data f (key "prototype") = some (.primitive d) ∧
    (∀ j, j ≠ f → t.heap.node j = h.heap.node j) := by
  rw [World.change] at ok
  cases role : h.role f <;> rw [role] at ok <;> try cases ok
  obtain ⟨o,node,ok⟩ := unpack ok
  obtain ⟨desc,own,ok⟩ := unpack ok
  cases desc with
  | accessor => cases ok
  | data old w e c =>
    cases w <;> cases e <;> cases c <;> try cases ok
    let replacement := Descriptor.data (.primitive d) true false false
    refine ⟨fun call => ⟨_,.own node own,.data (.replace node own)⟩,?_,
      fun j ne => Heap.node_setNode_other h.heap ne _⟩
    let a := o.put (key "prototype") replacement
    have hit : search (h.heap.setNode f a) f (key "prototype") 12 =
        some (some ⟨f,replacement⟩) :=
      search_iff.mp (.own (Heap.node_setNode node a) (o.own_put _ _))
    rw [World.data]
    exact repack hit rfl
end JsProof.Test262.GeneratorMeta

import Test262ObjectLineageConstructed

/-!
Caught prototype exceptions retain their exact source and state.
The immediate-prototype test does not require one universal choice of a
global object's prototype. A direct non-null ordinary edge suffices.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectLineage
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Lineage
variable {h t : World} {v : V}

theorem direct_parent {S : Type} {heap : Heap S} {g p : ObjectId} {o : Object}
    (r : Boxing.Realm S) (node : heap.node g = some o) (edge : o.prototype = some p) :
    objectGet r heap (.object g) = some (.normal (.object p),heap) ∧
    isPrototypeOf r heap (.object p) (.object g) = some (.normal true,heap) := by
  have seen : Lineage.contains heap g p = some true := by
    rw [Lineage.contains,node,Option.bind_some,edge]
    have lt := Heap.node_lt node
    cases size : heap.nodes.length with
    | zero => rw [size] at lt; exact False.elim (Nat.not_lt_zero g lt)
    | succ n => rw [Prototypes.walk,ite_eq_left (rfl : p = p)]
  refine ⟨?_,(object_test r seen).1⟩
  rw [object_agrees]
  exact direct_iff.mpr ⟨o,node,by rw [edge]; rfl⟩

theorem empty_failed (i : ObjectId) (bad : emptySource h i v = some (.typeError,t)) :
    Nullish v ∧ t = h := by
  rw [emptySource] at bad
  rcases coercion_cases realm h v with ⟨cause,ran⟩ | unsupported | ⟨j,u,ran,_⟩
  · rw [ran] at bad
    cases bad
    exact ⟨cause,rfl⟩
  · rw [unsupported] at bad
    cases bad
  · rw [ran] at bad
    change (do
      let o ← u.node j
      guard (!o.properties.any (fun pair => pair.2.enumerable))
      return (Objects.Completion.normal (Objects.Value.object i),u)) = _ at bad
    obtain ⟨_,_,bad⟩ := unpack bad
    obtain ⟨_,_,bad⟩ := unpack bad
    cases bad

theorem install_failed {i arg} (bad : install h i arg = some (.typeError,t)) :
    arg = .raw (.primitive .null) ∧ t = h := by
  have reject (v : V) (nonNull : ¬ Nullish v) (ran : emptySource h i v = some (.typeError,t)) :
      False := nonNull (empty_failed i ran).1
  cases arg with
  | raw x =>
    cases x with
    | object _ => cases bad
    | symbol id => exact False.elim (reject (.symbol id) (by rintro (a|a) <;> cases a) bad)
    | primitive x =>
      cases x with
      | undef => cases bad
      | null => cases bad; exact ⟨rfl,rfl⟩
      | flag x => exact False.elim (reject (.primitive (.flag x)) (by rintro (a|a) <;> cases a) bad)
      | number x => exact False.elim (reject (.primitive (.number x)) (by rintro (a|a) <;> cases a) bad)
      | text x => exact False.elim (reject (.primitive (.text x)) (by rintro (a|a) <;> cases a) bad)
      | big x => exact False.elim (reject (.primitive (.big x)) (by rintro (a|a) <;> cases a) bad)
  | data table =>
    rw [install] at bad
    obtain ⟨_,_,bad⟩ := unpack bad
    cases bad

theorem create_error {arg} (bad : ordinaryCreate h v arg = some (.typeError,t)) :
    (Prototypes.decode v = none ∧ t = h) ∨
    ∃ p, Prototypes.decode v = some p ∧ arg = .raw (.primitive .null) ∧
      Fresh h h.nodes.length p t := by
  rw [ordinaryCreate] at bad
  cases decode : Prototypes.decode v with
  | none =>
    rw [decode] at bad
    cases bad
    exact .inl ⟨rfl,rfl⟩
  | some p =>
    rw [decode] at bad
    obtain ⟨_,_,bad⟩ := unpack bad
    obtain ⟨argEq,state⟩ := install_failed bad
    refine .inr ⟨p,rfl,argEq,?_⟩
    rw [state]
    let fresh : Object := {prototype := p}
    exact ⟨fresh,rfl,rfl,h.allocate_fresh fresh,h.node_allocate fresh,
      fun _ _ node => Heap.allocate_preserves node fresh⟩

theorem Step.object_error {input} (caught : Step h (.throws (.get false input)) t) :
    ∃ x u, operand h input = some (x,u) ∧ Nullish x ∧ t = record (record u (.get false x .typeError)) .caught := by
  obtain ⟨_,_,⟨x,u,s,seen,query,rfl⟩,rfl⟩ := caught
  obtain ⟨bad,rfl⟩ := Lineage.object_error.mp query
  exact ⟨x,_,seen,bad,rfl⟩

theorem Step.reflect_error {input} (caught : Step h (.throws (.get true input)) t) :
    ∃ x u, operand h input = some (x,u) ∧ (∀ i, x ≠ .object i) ∧
      t = record (record u (.get true x .typeError)) .caught := by
  obtain ⟨_,_,⟨x,u,s,seen,query,rfl⟩,rfl⟩ := caught
  obtain ⟨bad,rfl⟩ := Lineage.reflect_error.mp query
  exact ⟨x,_,seen,bad,rfl⟩

theorem Step.receiver_error {receiver input}
    (caught : Step h (.throws (.contains true receiver input)) t) :
    ∃ x u id s, operand h receiver = some (x,u) ∧ operand u input = some (.object id,s) ∧
      Nullish x ∧ t = record (record s (.membership x (.object id) .typeError)) .caught := by
  obtain ⟨_,_,⟨x,u,arg,s,result,final,left,_,right,query,failure,rfl⟩,rfl⟩ := caught
  cases result with
  | typeError =>
    obtain ⟨⟨id,rfl⟩,bad,rfl⟩ := Lineage.receiver_error.mp query
    exact ⟨x,_,id,_,left,right,bad,rfl⟩
  | _ => cases failure
end JsProof.Test262.ObjectLineage

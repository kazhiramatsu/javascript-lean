import ObjectForInExact
import ObjectForInTotal

/-!
A transfer theorem for ordinary for-in. The observed keys, enumerable bits and parent pointers must be stable across each body callback. Existing values may change, including a global property used as the loop variable. No getter is invoked to test descriptor visibility.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.GlobalVisibility
open JsProof.Values JsProof.Objects
open JsProof.Objects.ForIn

structure Layout (o t : Object) : Prop where
  parent : t.prototype = o.prototype
  keys : t.ownKeys = o.ownKeys
  attrs : ∀ k, (t.own k).map Descriptor.enumerable = (o.own k).map Descriptor.enumerable

variable {S : Type} {h t u : Heap S} {o z : Object} {c : Cursor}

theorem Layout.refl (o : Object) : Layout o o := ⟨rfl,rfl,fun _ => rfl⟩

theorem Layout.trans (a : Layout o z) (b : Layout z v) : Layout o v :=
  ⟨b.parent.trans a.parent,b.keys.trans a.keys,fun k => (b.attrs k).trans (a.attrs k)⟩

theorem Layout.replace {d' : Descriptor} (existing : o.own k = some d)
    (same : d'.enumerable = d.enumerable) : Layout o (o.put k d') := by
  refine ⟨rfl,?_,?_⟩
  · rw [Object.ownKeys,Object.ownKeys,Object.creationOrder_put,existing];rfl
  · intro q
    by_cases eq : q = k
    · subst q;rw [Object.own_put,existing];exact congrArg some same
    · rw [Object.own_put_other _ eq]

theorem Layout.todo (rel : Layout o z) (c : Cursor) : c.keys z = c.keys o := by
  rw [Cursor.keys,Cursor.keys,names,names,rel.keys]

theorem Layout.absent (rel : Layout o z) (miss : o.own k = none) : z.own k = none := by
  have eq := rel.attrs k
  rw [miss] at eq
  cases hit : z.own k with
  | none => rfl
  | some d => rw [hit] at eq;cases eq

theorem Layout.found (rel : Layout o z) (hit : o.own k = some d) (yes : d.enumerable = flag) :
    ∃ d', z.own k = some d' ∧ d'.enumerable = flag := by
  have eq := rel.attrs k
  rw [hit] at eq
  cases got : z.own k with
  | none => rw [got] at eq;cases eq
  | some d' =>
    rw [got] at eq
    exact ⟨d',rfl,(Option.some.inj eq).trans yes⟩

def Related (h t : Heap S) := ∀ i o, h.node i = some o → ∃ z, t.node i = some z ∧ Layout o z

theorem Related.refl (h : Heap S) : Related h h := fun _ o node => ⟨o,node,.refl _⟩

theorem Related.trans (a : Related h t) (b : Related t u) : Related h u := by
  intro i o node
  obtain ⟨z,seen,rel⟩ := a i o node
  obtain ⟨v,last,rel'⟩ := b i z seen
  exact ⟨v,last,rel.trans rel'⟩

theorem Related.replace (node : h.node i = some o) (rel : Layout o z) :
    Related h (h.setNode i z) := by
  intro j p seen
  by_cases eq : j = i
  · subst j;cases Option.some.inj (node.symm.trans seen)
    exact ⟨z,Heap.node_setNode node _,rel⟩
  · exact ⟨p,(Heap.node_setNode_other _ eq _).trans seen,.refl _⟩

theorem Related.step (a : Related h t) (s : Step h c outcome) : Step t c outcome := by
  cases s with
  | stop stop => exact .stop stop
  | parent active node empty =>
    obtain ⟨z,hit,rel⟩ := a _ _ node
    have up := Step.parent (h:=t) active hit ((rel.todo _).trans empty)
    unfold Cursor.up at up ⊢
    rw [rel.parent] at up;exact up
  | visited active node pending seen =>
    obtain ⟨z,hit,rel⟩ := a _ _ node
    exact .visited active hit ((rel.todo _).trans pending) seen
  | removed active node pending fresh miss =>
    obtain ⟨z,hit,rel⟩ := a _ _ node
    exact .removed active hit ((rel.todo _).trans pending) fresh (rel.absent miss)
  | hidden active node pending fresh own hidden =>
    obtain ⟨z,hit,rel⟩ := a _ _ node
    obtain ⟨d',slot,no⟩ := rel.found own hidden
    exact .hidden active hit ((rel.todo _).trans pending) fresh slot no
  | visible active node pending fresh own visible =>
    obtain ⟨z,hit,rel⟩ := a _ _ node
    obtain ⟨d',slot,yes⟩ := rel.found own visible
    exact .visible active hit ((rel.todo _).trans pending) fresh slot yes

end JsProof.Test262.GlobalVisibility

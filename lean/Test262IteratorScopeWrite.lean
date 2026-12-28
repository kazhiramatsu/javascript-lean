import Test262IteratorScopeRead

/-!
Observable propertyHelper operations on a null-prototype object.
Each enabled assertion reads the current data property, verifies its
attributes, writes and restores a distinct trial value and then removes
the own key. Track these changes across the whole statement sequence.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorScope
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (Probe Helpers World ascii)
open KeyedTable.Read (Reader take text word datum)
open IteratorPlan (staticRead static_get)
open IteratorProps.Read (flags boolean)
open IteratorFrom.Read (close)
open IteratorStream.Read (checkStart)
open Assign (lengthKey)
open Iteration
open IteratorMembers (start scope listId scopeKey protoId)

open GeneratorMeta (poisonCall)

abbrev History := List Text

def yes : V := .primitive (.flag true)
def entry := Descriptor.fresh yes
def test := str "unlikelyValue"

def remaining : History → Text → Option Descriptor
  | [],k => scope.own (.string k)
  | x::xs,k => if k = x then none else remaining xs k

structure Current (h : Store) (removed : History) (o : Object) : Prop where
  here : h.node listId = some o
  parent : o.prototype = none
  fields : ∀ k, o.own (.string k) = remaining removed k

theorem initial : Current start.heap [] scope :=
  ⟨IteratorMembers.scope_holder.2.1,rfl,fun _ => rfl⟩

def Expected.matches (e : Expected) :=
  decide (e.value = .flag true ∧ e.writable = true ∧ e.enumerable.getD true = true ∧
    e.configurable = true)

def Check.accept (removed : History) (c : Check) :=
  decide (remaining removed c.name = some entry) && c.expected.matches

def Slot (h t : Store) (c : Check) : Prop :=
  let k := Key.string c.name
  c.expected.matches = true ∧
  (∃ obj, h.node listId = some obj ∧ obj.own k = some entry) ∧
  Get poisonCall h listId k (.object listId) 1 (.normal yes,h) ∧
  Properties.Enumerates h listId k ∧
  ∃ restored,
    GeneratorMeta.TestedWrite h listId k yes true restored ∧
    GeneratorMeta.TestedDelete restored listId k true t

variable {h : Store} {removed : History} {o : Object} {c : Check}

theorem written (cur : Current h removed o) (ok : c.accept removed = true) :
    ∃ t next, Slot h t c ∧ Current t (c.name::removed) next := by
  rw [Check.accept,Bool.and_eq_true,decide_eq_true_eq] at ok
  let k := Key.string c.name
  have found : o.own k = some (.data yes true true true) :=
    (cur.fields _).trans ok.1
  let updated := o.put k (.fresh test)
  let changed := h.setNode listId updated
  have up : changed.node listId = some updated := Heap.node_setNode cur.here _
  have trial : updated.own k = some (.data test true true true) := o.own_put _ _
  let original := updated.put k entry
  let ready := changed.setNode listId original
  have atReady : ready.node listId = some original := Heap.node_setNode up _
  have saved : original.own k = some entry := updated.own_put _ _
  obtain ⟨removedKey,node,absent⟩ := Properties.delete_present atReady saved rfl
  refine ⟨ready.setNode listId (original.erase k),original.erase k,?_,node,cur.parent,?_⟩
  · refine ⟨ok.2,⟨_,cur.here,found⟩,⟨_,.own cur.here found,.data⟩,
      .own cur.here found rfl,ready,?_,⟨true,_,removedKey,node,?_⟩⟩
    · have distinct : yes ≠ test := by intro e;cases e
      exact ⟨test,changed,changed,test,true,rfl,distinct,
        ⟨_,.own cur.here found,.data (.replace cur.here found)⟩,
        ⟨_,.own up trial,.data⟩,rfl,
        ⟨_,.own up trial,.data (.replace up trial)⟩⟩
    · rw [absent];rfl
  · intro x
    rw [remaining]
    by_cases eq : x = c.name
    · rw [ite_eq_left eq,eq]
      exact original.own_erase _
    · have diff : Key.string x ≠ k := fun hit => eq (Key.string.inj hit)
      rw [ite_eq_right eq,original.own_erase_other diff,updated.own_put_other diff,
        o.own_put_other diff,cur.fields]
end JsProof.Test262.IteratorScope

import FlowModuleDeferredCommand
import FlowVisit

/-!
The independent trigger table predicts a real request to the VM.
For a fresh cell the decision does not depend on the body's result.
A reported visit always starts with an empty cache in the fixture.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleDeferredComposition
open ModuleDeferred (Cell Body Action Linked)
open Flow (Plan Runs)
open Flow.Effect (onSuccess)

open ModuleDeferred (Operation usesExports mapped Dependency)
open Flow (Visits)

variable {S : Type} {m : Linked S}

theorem mapped_name {k : ModuleNamespace.Key} (h : usesExports k = true) :
    ∃ x, mapped k = some x := by
  cases k with
  | name x =>
    refine ⟨x,?_⟩
    rw [mapped,ite_eq_right (of_decide_eq_true h)]
  | _ => cases h

theorem ordinary_keys {k : ModuleNamespace.Key} (h : usesExports k = false) :
    k = .name "then" ∨ k = .tag ∨ k = .iterator ∨ k = .fresh := by
  cases k with
  | name x =>
    have equal : x = "then" := Decidable.byContradiction (of_decide_eq_false h)
    exact .inl (congrArg _ equal)
  | tag => exact .inr (.inl rfl)
  | iterator => exact .inr (.inr (.inl rfl))
  | fresh => exact .inr (.inr (.inr rfl))

theorem requests (op : Operation) (owner : String) (s : S)
    (e : Flow.Expansion (Cell S) Unit (Outcome Runtime.Error)) (trigger : op.triggers = true) :
    Visits e (operation m owner op) ⟨s,none⟩ () ⟨s,none⟩ := by
  cases op with
  | reflect | assign => cases trigger
  | ownKeys => exact .read .here
  | read _ k | contains _ k | descriptor k | remove k | define k _ | field k _ | superSet k _ =>
    obtain ⟨x,key⟩ := mapped_name (k := k) trigger
    rw [operation]
    first
    | rw [get,own,key]
    | rw [has,key]
    | rw [own,key]
    | rw [deleteKey,has,key]
    | rw [defineOwn,own,key]
    | rw [createData,defineOwn,own,key]
    | rw [receiverSet,own,key]
    exact .read .here

theorem skips (op : Operation) (owner : String) (c : Cell S)
    (sys : System S) (skip : op.triggers = false) :
    Runs sys (operation m owner op) c (.ok ()) c := by
  cases op with
  | reflect q => cases q <;> exact .done
  | assign => exact .done
  | ownKeys => cases skip
  | read _ k | contains _ k | descriptor k | remove k | field k _ | superSet k _ =>
    rcases ordinary_keys (k := k) skip with rfl|rfl|rfl|rfl <;> exact .done
  | define k text =>
    rcases ordinary_keys (k := k) skip with rfl|rfl|rfl|rfl <;> try exact .done
    let desc := ModuleDeferred.ordinary .tag
    let b := desc.any (fun d => ModuleNamespace.compatible d {value := some (.scalar (.text text))})
    change Runs sys (caught (enforce (.done (.ok b)))) c (.ok ()) c
    cases b <;> exact .done

theorem trigger_iff (op : Operation) (owner : String) (s : S)
    (e : Flow.Expansion (Cell S) Unit (Outcome Runtime.Error)) :
    (∃ t, Visits e (operation m owner op) ⟨s,none⟩ () t) ↔ op.triggers = true := by
  constructor
  · rintro ⟨t,visit⟩
    cases h : op.triggers with
    | true => rfl
    | false =>
      have run := skips (m := m) op owner ⟨s,none⟩ ⟨e,fun _ _ => False⟩ h
      exact False.elim (run.authorized () t visit)
  · exact fun h => ⟨_,requests op owner s e h⟩

theorem miss_only (d : Dependency) (owner op log u)
    (visit : Visits (expand d.linked.body) (operation d.linked owner op) ⟨log,none⟩ () u) :
    u.cached = none :=
  (cache_guarded d owner op log).authorized () u visit

end JsProof.Test262.ModuleDeferredComposition

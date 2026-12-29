import Test262ErrorRenderRealm
import Test262ErrorFamilyRealm

/-!
Current ECMA-262 §20.5.2.1 Error.isError. The slot is the same one used by the standard Object tag, independent of changes to descriptors, constructors, prototype chains and Symbol.toStringTag. Prove stability across arbitrary allocations and exact visible copies.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErrorIdentity
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (tags text ownsData)
open ErrorFamily (Family)

abbrev V := Objects.Value
abbrev Store := ErrorRender.Store

def isError (h : Store) : V → Bool
  | .object i => ownsData h i
  | _ => false

def Branded (h : Store) (v : V) := ∃ i, v = .object i ∧ i ∈ h.extra

theorem owns_iff (ids : List ObjectId) :
    ids.any (fun i => decide (j = i)) = true ↔ j ∈ ids := by
  induction ids with
  | nil => exact ⟨fun e => (by cases e),fun e => by cases e⟩
  | cons i tail ih =>
    rw [List.any_cons,Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]

theorem isError_iff {h : Store} {v : V} : isError h v = true ↔ Branded h v := by
  cases v with
  | object i =>
    exact ⟨fun b => ⟨i,rfl,(owns_iff _).mp b⟩,fun ⟨_,e,hit⟩ => by
      cases e
      exact (owns_iff _).mpr hit⟩
  | primitive | symbol =>
    exact ⟨fun b => (by cases b),fun ⟨_,e,_⟩ => by cases e⟩

theorem tag_slot (h : Store) (i : ObjectId) (call : Calls (List ObjectId)) :
    isError h (.object i) = ((tags call).slots h i).errorData := rfl

theorem ignores_properties (h : Store) (v : V) (j : ObjectId) (o : Object) :
    isError (h.setNode j o) v = isError h v := by cases v <;> rfl

def Live (h : Store) := ∀ i ∈ h.extra, i < h.nodes.length

def place (h : Store) (data : Bool) (o : Object) : ObjectId × Store :=
  let (i,t) := h.allocate o
  if data then (i,{t with extra := i :: t.extra}) else (i,t)

theorem place_id (h : Store) (b : Bool) (o : Object) :
    (place h b o).1 = h.nodes.length := by cases b <;> rfl

theorem place_node (h : Store) (b : Bool) (o : Object) :
    (place h b o).2.node h.nodes.length = some o := by
  cases b <;> exact h.node_allocate o

theorem place_preserves {h : Store} {i : ObjectId} {old : Object} (b : Bool)
    (o : Object) (node : h.node i = some old) :
    (place h b o).2.node i = some old := by
  cases b <;> exact Heap.allocate_preserves node o

theorem Live.next {h : Store} (ok : Live h) (b : Bool) (o : Object) :
    Live (place h b o).2 := by
  have prev : ∀ i ∈ h.extra, i < (h.nodes ++ [o]).length := by
    intro i hit
    rw [List.length_append]
    exact Nat.lt_of_lt_of_le (ok i hit) (Nat.le_add_right _ _)
  cases b with
  | false => exact prev
  | true =>
    intro i hit
    change i ∈ h.nodes.length :: h.extra at hit
    change i < (h.nodes ++ [o]).length
    cases hit with
    | head => rw [List.length_append];exact Nat.lt_succ_self _
    | tail _ seen => exact prev i seen

theorem Live.fresh {h : Store} (ok : Live h) (b : Bool) (o : Object) :
    isError (place h b o).2 (.object h.nodes.length) = b := by
  cases b with
  | true =>
    apply isError_iff.mpr
    exact ⟨_,rfl,List.Mem.head h.extra⟩
  | false =>
    change isError h (.object h.nodes.length) = false
    cases yes : isError h (.object h.nodes.length) with
    | false => rfl
    | true =>
      obtain ⟨i,e,seen⟩ := isError_iff.mp yes
      cases e
      exact (Nat.lt_irrefl _ (ok _ seen)).elim

theorem old_brand (h : Store) (b : Bool) (o : Object) (prior : i < h.nodes.length) :
    isError (place h b o).2 (.object i) = isError h (.object i) := by
  cases b with
  | false => rfl
  | true =>
    change (decide (i = h.nodes.length) || _) = _
    rw [decide_eq_false (Nat.ne_of_lt prior)]
    rfl

theorem copied_object {h : Store} (ok : Live h) (o : Object) :
    let a := (place h true o).2
    let b := (place a false o).2
    b.node h.nodes.length = b.node a.nodes.length ∧
      isError b (.object h.nodes.length) = true ∧ isError b (.object a.nodes.length) = false := by
  have earlier : h.nodes.length < (place h true o).2.nodes.length := by
    change h.nodes.length < (h.nodes ++ [o]).length
    rw [List.length_append]
    exact Nat.lt_succ_self _
  exact ⟨(place_preserves false o (place_node h true o)).trans (place_node _ _ _).symm,
    (old_brand _ false o earlier).trans (ok.fresh true o),(ok.next true o).fresh false o⟩

end JsProof.Test262.ErrorIdentity

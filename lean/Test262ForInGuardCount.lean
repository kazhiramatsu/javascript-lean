import ObjectForInExact
import Test262ForInOrderSetup
import Test262ForOfScopeCell

/-!
A query in the body first checks for a direct descriptor. It
increments its counter only when the iterated string also equals
the selected name. The total is at most one on any still walk.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForInGuard
open JsProof.Values (Text)
open GeneratorMeta (ascii key str Store)
open Objects.ForIn (run still Walk start Visible)
open ForOf.Lexical (Atom Answer Memory load globals num)
open Completions (Scalar)

def own (o : Objects.Object) (q : Text) : Nat :=
  if (o.own (.string q)).isSome then 1 else 0

def count (o : Objects.Object) (q : Text) : List Text → Nat
  | [] => 0
  | k::ks => (if q = k then own o k else 0) + count o q ks

theorem absent {q : Text} {keys : List Text} (miss : q ∉ keys) (o : Objects.Object) :
    count o q keys = 0 := by
  induction keys with
  | nil => rfl
  | cons k keys ih =>
    have ne : q ≠ k := fun eq => miss (List.mem_cons.mpr (.inl eq))
    rw [count,ite_eq_right ne,ih (fun mem => miss (.tail _ mem))]

theorem present {q : Text} {keys : List Text} (once : keys.Nodup) (hit : q ∈ keys)
    (o : Objects.Object) : count o q keys = own o q := by
  induction keys with
  | nil => cases hit
  | cons k keys ih =>
    obtain ⟨new,fresh⟩ := List.nodup_cons.mp once
    cases hit with
    | head => rw [count,ite_eq_left rfl,absent new,Nat.add_zero]
    | tail _ mem =>
      have ne : q ≠ k := by rintro rfl; exact new mem
      rw [count,ite_eq_right ne,ih fresh mem,Nat.zero_add]

theorem tally {S : Type} {h t : Objects.Heap S} {id keys} (o : Objects.Object) (walk : Walk still h (start id) keys t) (q : Text) :
    count o q keys ≤ 1 ∧ (count o q keys = 1 ↔
      Visible h (some id) q ∧ (o.own (.string q)).isSome = true) := by
  obtain ⟨_,unique,spec⟩ := walk.exact id
  rw [← spec q]
  cases seen : Objects.ForIn.recorded q keys with
  | true =>
    have member := Objects.ForIn.recorded_iff.mp seen
    rw [present unique member]
    unfold own
    cases (o.own (.string q)).isSome with
    | true => exact ⟨Nat.le_refl _,fun _ => ⟨member,rfl⟩,fun _ => rfl⟩
    | false => exact ⟨Nat.zero_le _,(fun h => by cases h),(fun h => by cases h.2)⟩
  | false =>
    have miss : q ∉ keys := by
      intro ok
      have yes := Objects.ForIn.recorded_iff.mpr ok
      rw [seen] at yes
      cases yes
    rw [absent miss]
    exact ⟨Nat.zero_le _,(fun h => by cases h),fun h => False.elim (miss h.1)⟩

theorem recorded {S : Type} {h t : Objects.Heap S} {id o keys}
    (owner : h.node id = some o) (walk : Walk still h (start id) keys t) (q : Text) :
    count o q keys ≤ 1 ∧ (count o q keys = 1 ↔
      ∃ d, o.own (.string q) = some d ∧ d.enumerable = true) := by
  obtain ⟨bound,iff⟩ := tally o walk q
  refine ⟨bound,iff.trans ?_⟩
  constructor
  · rintro ⟨visible,yes⟩
    cases field : o.own (.string q) with
    | none => rw [field] at yes; cases yes
    | some d => exact ⟨d,rfl,(Objects.ForIn.own_visible owner field).mp visible⟩
  · rintro ⟨d,field,en⟩
    exact ⟨(Objects.ForIn.own_visible owner field).mpr en,by rw [field]; rfl⟩

end JsProof.Test262.ForInGuard

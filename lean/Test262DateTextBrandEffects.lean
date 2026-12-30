import Test262DateTextBrandReceivers

/-! One synchronous assert.throws callback per array element. The
captured var binding is consumed before advancing the iterator. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000
namespace JsProof.Test262.DateTextBrand
open Objects Dates
open DateNoSlot (realm Ready W)
open GeneratorMeta (key V)
open Dates.CallNow (Reading)

inductive Loop : W → List V → W → Nat → Prop where
  | done : Loop w [] w 0
  | check : DateNoSlot.Resolved w .text → DateBrand.Rejected w self [] →
      DateRealm.Caught realm w u → Loop u xs t n → Loop w (self :: xs) t (n+1)

theorem run {w : W} (ready : Ready w) (safe : All w xs) :
    ∃ t, Loop w xs t xs.length ∧ w.extendsHeap t := by
  induction xs generalizing w with
  | nil => exact ⟨_,.done,w.refl⟩
  | cons x xs ih =>
    cases safe with
    | cons first rest =>
      obtain ⟨u,caught,ext⟩ := DateRealm.caught ready.live
      obtain ⟨t,ran,more⟩ := ih (ready.keep ext) (keep rest ext)
      exact ⟨_,.check (ready.resolves .text)
        (fun _ => (rejected_iff []).mpr (absent first)) caught ran,World.append ext more⟩

theorem count {w t : W} (h : Loop w xs t n) :
    n = xs.length ∧ t.heap.nodes.length = w.heap.nodes.length + n := by
  induction h with
  | done => exact ⟨rfl,rfl⟩
  | @check w self u xs t n _ _ caught _ ih =>
    obtain ⟨_,eq,_⟩ := caught
    unfold DateRealm.raise at eq
    cases eq
    refine ⟨congrArg Nat.succ ih.1,?_⟩
    rw [ih.2,← Nat.add_assoc,Nat.add_right_comm]
    change (w.heap.nodes ++ [_]).length + n = _
    rw [List.length_append]
    rfl

theorem all (now : Reading) (xs : List Primitive) :
    ∃ u t, Loop (proxy now) refs u 5 ∧ Loop u (xs.map Primitive.self) t xs.length ∧
      (proxy now).extendsHeap t ∧ t.internal targetId = some (millis now) := by
  have h := present now
  have ready := DateNoSlot.ready.keep h.parent
  obtain ⟨u,first,ext⟩ := run ready (references now)
  obtain ⟨t,last,endExt⟩ := run (ready.keep ext) (primitives u xs)
  rw [List.length_map] at last
  have both := World.append ext endExt
  have node : (proxy now).heap.node targetId = some (DateRealm.plain realm) := rfl
  exact ⟨_,_,first,last,both,(both.2 _ _ node).2⟩

end JsProof.Test262.DateTextBrand

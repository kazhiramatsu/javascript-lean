import Test262DateTextBrandRead

/-! The array iteration and the slot checks are independent of the
particular millisecond supplied by the host. Thirteen callbacks in the
standard case are derived from the two actual array lengths. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000
namespace JsProof.Test262.DateTextBrand
open Objects Dates
open DateNoSlot (realm Ready W)
open GeneratorMeta (key V)
open Dates.CallNow (Reading)

def check (p : Program) :=
  p.first && p.second && (RegExpSyntax.literal p.pattern).isSome &&
  enumerated (p.values.map Primitive.self)

structure Verified (p : Program) : Prop where
  first : p.first = true
  second : p.second = true
  regexp : ∃ literal, RegExpSyntax.literal p.pattern = some literal
  objects : Enumerated refs
  primitive : Enumerated (p.values.map Primitive.self)
  results : ∀ now, Installed now ∧
    ∃ u t, Loop (proxy now) refs u 5 ∧ Loop u (p.values.map Primitive.self) t p.values.length ∧
      (proxy now).extendsHeap t ∧ t.internal targetId = some (millis now) ∧
      t.heap.nodes.length = (proxy now).heap.nodes.length + 5 + p.values.length

theorem verified (h : check p = true) : Verified p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at h
  obtain ⟨⟨⟨a,b⟩,rx⟩,list⟩ := h
  refine ⟨a,b,?_,ordinary,enumeration list,?_⟩
  · cases eq : RegExpSyntax.literal p.pattern with
    | none => rw [eq] at rx;cases rx
    | some x => exact ⟨x,rfl⟩
  · intro now
    obtain ⟨u,t,one,two,kept,slot⟩ := all now p.values
    exact ⟨present now,u,t,one,two,kept,slot,by rw [(count two).2,(count one).2]⟩

end JsProof.Test262.DateTextBrand

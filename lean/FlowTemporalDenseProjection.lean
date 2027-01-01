import FlowTemporalDenseNext

/-!
Both the existing relational poststates and the no-note variant have
the same observable heap. Only the latter specifies the entire Temporal
world at each allocation, including internal slots beyond the heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDense
open Objects Objects.Temporal
open GeneratorMeta (V key)
open TemporalMerge (Calendars)
open TemporalBoundary (Host)
open TemporalBoundary.Dense
open Flow (Runs)
variable {S α β : Type} {w t u m : World S} {a b l h : Calendars}
  {i j : ObjectId} {n : Nat} {v : V} {vs : List V} {r : Host}

open Iteration
open TemporalMonth (running)

theorem yielded {canonical : Bool} :
    Pass (next r i n (some v) canonical) w a t b ↔ Yield r i n w v t ∧
      (canonical = true → t = frame none w t.heap) ∧ b = a := by
  rw [next_iff,inspect,before_iff,before_iff,check_iff]
  have act := advance_iff (w:=w) (i:=i) (n:=n) (r:=r) (j:=w.heap.nodes.length)
    (z:=running t i (n+1))
  exact ⟨fun ⟨op,fr,⟨done,read,kept,_⟩,eq⟩ =>
      ⟨⟨act.mp op,done,read,kept⟩,fr,eq⟩,
    fun ⟨h,fr,eq⟩ => ⟨act.mpr h.step,fr,⟨h.done,h.value,h.kept,rfl,rfl⟩,eq⟩⟩

theorem ended {canonical : Bool} :
    Pass (next r i n none canonical) w a t b ↔ Stop r i n w t ∧
      (canonical = true → t = frame none w t.heap) ∧ b = a := by
  rw [next_iff,inspect,before_iff,check_iff]
  have act := advance_iff (w:=w) (i:=i) (n:=n) (r:=r) (j:=w.heap.nodes.length)
    (z:=Indexed.stopped (running t i n))
  exact ⟨fun ⟨op,fr,⟨done,kept,_⟩,eq⟩ => ⟨⟨act.mp op,done,kept⟩,fr,eq⟩,
    fun ⟨h,fr,eq⟩ => ⟨act.mpr h.step,fr,⟨h.done,h.kept,rfl,rfl⟩,eq⟩⟩

theorem yield_iff :
    Pass (next r i n (some v)) w a t b ↔ Yield r i n w v t ∧ b = a :=
  yielded.trans ⟨fun ⟨run,_,eq⟩ => ⟨run,eq⟩,
    fun ⟨run,eq⟩ => ⟨run,(fun h => False.elim (Bool.false_ne_true h)),eq⟩⟩

theorem stop_iff :
    Pass (next r i n none) w a t b ↔ Stop r i n w t ∧ b = a :=
  ended.trans ⟨fun ⟨run,_,eq⟩ => ⟨run,eq⟩,
    fun ⟨run,eq⟩ => ⟨run,(fun h => False.elim (Bool.false_ne_true h)),eq⟩⟩

theorem canonical_yield {tail : List V} (a : Calendars) (h : Table r w i vs)
    (found : vs.drop n = v::tail) :
    Pass (next r i n (some v) true) w a (result r w v false) a :=
  yielded.mpr ⟨pull h found,fun _ => rfl,rfl⟩

theorem canonical_stop (a : Calendars) (h : Table r w i vs) (over : vs.drop n = []) :
    Pass (next r i n none true) w a (result r w .undef true) a :=
  ended.mpr ⟨stop h over,fun _ => rfl,rfl⟩

theorem projection {x y : Option V} {left right : Bool}
    (one : Pass (next r i n x left) w a t b)
    (two : Pass (next r i n y right) w a u l) :
    t.heap = u.heap ∧ b = l := by
  obtain ⟨first,_,_,eq⟩ := next_iff.mp one
  obtain ⟨second,_,_,same⟩ := next_iff.mp two
  exact ⟨(Prod.mk.inj (Option.some.inj (first.symm.trans second))).2,eq.trans same.symm⟩

end JsProof.Test262.TemporalDense

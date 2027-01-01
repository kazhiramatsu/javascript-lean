import FlowTemporalDenseBindings
import FlowTemporalFieldsBag

/-!
A duration is a genuine branded allocation. Both the fresh id and the
complete world are determined by the payload and the current world.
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

open Civil.Shift (Amount)
variable {d : Amount} {o : Object}

def push (o : Object) (i : ObjectId) : Program S :=
  expect (TemporalWorld.allocate o) i

theorem push_iff : Pass (push o i) w a t b ↔
    i = w.heap.nodes.length ∧ t = w.push o none ∧ b = a := by
  rw [push,expect_iff,TemporalWorld.allocate_iff]
  exact ⟨fun ⟨⟨id,eq⟩,same⟩ => ⟨id.symm,eq.symm,same⟩,
    fun ⟨id,eq,same⟩ => ⟨⟨id.symm,eq.symm⟩,same⟩⟩

def duration (r : Host) (d : Amount) (i : ObjectId) : Program S :=
  expect (TemporalFields.create (fun _ => r.durationProto) (.duration d.duration)) i

theorem duration_iff :
    Pass (duration r d i) w a t b ↔ TemporalBoundary.NewSpan r d w i t ∧ b = a := by
  rw [duration,expect_iff,TemporalFields.create_iff]
  exact ⟨fun ⟨⟨made,created⟩,eq⟩ => ⟨⟨made,created,
    ⟨created.2.2.1,created.2.2.2.1,created.2.2.2.2.1⟩,created.2.2.2.2.2.2⟩,eq⟩,
    fun ⟨new,eq⟩ => ⟨⟨new.create,new.created⟩,eq⟩⟩

theorem creation_id {proto : Family → ObjectId} {x : Payload}
    (made : w.create proto x = some (i,t)) : i = w.heap.nodes.length := by
  rw [World.create] at made
  split at made <;> cases made
  rfl

theorem duration_unique (left : Pass (duration r d i) w a t b)
    (right : Pass (duration r d j) w a u l) : i = j ∧ t = u ∧ b = l := by
  obtain ⟨one,eq⟩ := duration_iff.mp left
  obtain ⟨two,same⟩ := duration_iff.mp right
  obtain ⟨x,y⟩ := Prod.mk.inj (Option.some.inj (one.create.symm.trans two.create))
  exact ⟨x,y,eq.trans same.symm⟩

end JsProof.Test262.TemporalDense

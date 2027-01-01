import FlowTemporalDenseEmbed

/-!
A dense-array transition computes the entire new heap. Legacy traces
specify only a frame condition on other internal slots and say nothing
about the symbol supply. A note may choose those fields only. With no
note we keep the symbol supply and clear the slot of the new object.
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

structure Metadata where
  internal : ObjectId → Option Payload
  symbol : SymbolId

def frame (note : Option Metadata) (w : World S) (new : Heap S) : World S :=
  match note with
  | none => ⟨new,fun j => if j = w.heap.nodes.length then none else w.internal j,w.symbol⟩
  | some x => ⟨new,x.internal,x.symbol⟩

theorem heap_only {note : Option Metadata} {h : Heap S} :
    (frame note w h).heap = h := by cases note <;> rfl

theorem clear {o : Object} :
    frame none w (w.heap.allocate o).2 = w.push o none := rfl

abbrev Compute (S α : Type) := World S → Option (α × Heap S)

def perform (f : Compute S α) (note : Option Metadata) (expected : α) : Program S :=
  expect (.action (fun w => do
    let (ans,out) ← f w
    return (ans,frame note w out)) "failed dense array operation") expected

theorem perform_iff {f : Compute S α} {note : Option Metadata} {x : α} :
    Pass (perform f note x) w a t b ↔
      f w = some (x,t.heap) ∧ t = frame note w t.heap ∧ b = a := by
  rw [perform,expect_iff,Runs.action_iff]
  constructor
  · rintro ⟨out,rfl⟩
    obtain ⟨⟨val,new⟩,ok,eq⟩ := Assign.bind_some_iff.mp out
    cases eq
    rw [heap_only]
    exact ⟨ok,rfl,rfl⟩
  · rintro ⟨hit,same,rfl⟩
    rw [hit]
    exact ⟨congrArg (fun world => some (x,world)) same.symm,rfl⟩

def recorded (f : Compute S α) (x : α) : Program S :=
  choose fun note => perform f note x

theorem recorded_iff {f : Compute S α} {x : α} :
    Pass (recorded f x) w a t b ↔ f w = some (x,t.heap) ∧ b = a := by
  rw [recorded,choose_iff]
  constructor
  · rintro ⟨note,ran⟩
    obtain ⟨ok,_,same⟩ := perform_iff.mp ran
    exact ⟨ok,same⟩
  · rintro ⟨ok,rfl⟩
    exact ⟨some ⟨t.internal,t.symbol⟩,perform_iff.mpr ⟨ok,rfl,rfl⟩⟩

theorem computed_heap {f : Compute S α} {x y : α}
    (left : Pass (recorded f x) w a t b) (right : Pass (recorded f y) w a u l) :
    x = y ∧ t.heap = u.heap := by
  exact Prod.mk.inj (Option.some.inj
    ((recorded_iff.mp left).1.symm.trans (recorded_iff.mp right).1))

end JsProof.Test262.TemporalDense

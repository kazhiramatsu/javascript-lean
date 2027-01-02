import FlowClassStringCustomSeries

/-! The choice of heap is explicit for declarations only. Reading the live prototype, allocating the receiver and ordinary writes always use the current machine state. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCustom.CustomFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine insist expectTrue Confirms)
open StringScripts (World State getter proto)
open StringScripts.StringFlow (V fire fires)
open StringOverride (Declared declare)
open StringOverride.OverrideFlow (allocate allocate_iff)
open StringFactory (keys)

structure Layout where
  constructorPair : Option Candidate := none
  fields : List Candidate := []

def fresh (h : World) : Frame := ⟨h,[]⟩

def inheritField (fn : ObjectId) (m : Member) (cs : List Candidate) : Task ObjectId :=
  (heap.embed (Flow.ConstructorPair.prototype getter keys fn)).bind fun p =>
  (members .assignment p [m] cs).bind fun _ =>
    heap.embed (Flow.ConstructorPair.enterPlan getter keys fn)

theorem inherit_iff {fn m cs t f i} :
    Runs machine (inheritField fn m cs) (fresh t) i f ↔
    ∃ p u g w, Strings.Factory.Read getter keys t fn p u ∧
      Runs machine (members .assignment p [m] cs) (fresh u) () g ∧
      Strings.Factory.Entered getter keys g.heap fn i w ∧ f = ⟨w,g.methods⟩ := by
  rw [inheritField,Runs.bind_iff]
  constructor
  · rintro ⟨p,_,read,rest⟩
    obtain ⟨u,seen,rfl⟩ := heap.frame.mp read
    obtain ⟨_,g,inst,ran⟩ := Runs.bind_iff.mp rest
    obtain ⟨w,entered,rfl⟩ := heap.frame.mp ran
    exact ⟨p,u,g,w,Flow.ConstructorPair.prototype_iff.mp seen,inst,
      Flow.ConstructorPair.enter_iff.mp entered,rfl⟩
  rintro ⟨p,u,g,w,read,inst,alloc,rfl⟩
  exact ⟨p,_,heap.frame.mpr ⟨u,Flow.ConstructorPair.prototype_iff.mpr read,rfl⟩,
    .bind inst (heap.frame.mpr ⟨w,Flow.ConstructorPair.enter_iff.mpr alloc,rfl⟩)⟩

def build (l : Layout) : Base → Task ObjectId
  | .literal fields =>
      (heap.embed (StringScripts.StringFlow.allocate (proto 0))).bind fun i =>
      (members .literal i fields l.fields).bind fun _ => .done i
  | .function => (issue l.constructorPair).bind fun ids => .done ids.1
  | .instanceValue item =>
      (issue l.constructorPair).bind fun ids => inheritField ids.1 item l.fields

end JsProof.Test262.StringCustom.CustomFlow

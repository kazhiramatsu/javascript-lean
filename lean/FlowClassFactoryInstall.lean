import FlowClassFactoryPrepare

/-! Read the function binding at each use. A prototype write has its own target and runs before any instance allocation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringFactory.FactoryFlow
open Objects
open Values (Datum)
open Flow (Runs)
open Flow.Linear (machine)
open StringScripts (World getter)
open StringScripts.StringFlow (V allocate)
open StringCalls (remember)

open Flow.ConstructorPair (prototype prototype_iff)

def binding (b : Build) (fn : ObjectId) : Code Unit :=
  .read fun f =>
    Flow.Linear.expectTrue (decide (f.scope.heap.extra.read b.functionName = some (.object fn)))

theorem binding_iff {b fn f u} : Runs machine (binding b fn) f () u ↔
    f.scope.heap.extra.read b.functionName = some (.object fn) ∧ u = f := by
  rw [binding,Runs.read_iff,(Flow.Linear.Confirms.test ..).run]
  exact ⟨fun ⟨ok,eq⟩ => ⟨of_decide_eq_true ok,eq⟩,fun ⟨ok,eq⟩ => ⟨decide_eq_true ok,eq⟩⟩

def install (b : Build) (fn : ObjectId) : Code Unit :=
  (binding b fn).bind fun _ =>
  (heap.embed (prototype getter keys fn)).bind fun parent =>
    body parent .undef [b.transfer]

theorem install_iff {b fn f loan} : Runs machine (install b fn) f () loan ↔
    f.scope.heap.extra.read b.functionName = some (.object fn) ∧
    ∃ parent x, Strings.Factory.Read getter keys f.scope.heap fn parent x ∧
      Applied parent .undef (f.next x) [b.transfer] loan := by
  rw [install,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,name,more⟩
    obtain ⟨bound,rfl⟩ := binding_iff.mp name
    obtain ⟨parent,_,read,step⟩ := Runs.bind_iff.mp more
    obtain ⟨x,hit,rfl⟩ := heap.frame.mp read
    exact ⟨bound,parent,x,prototype_iff.mp hit,body_iff.mp step⟩
  rintro ⟨bound,parent,x,hit,step⟩
  exact ⟨(),f,binding_iff.mpr ⟨bound,rfl⟩,
    .bind (heap.frame.mpr ⟨x,prototype_iff.mpr hit,rfl⟩) (body_iff.mpr step)⟩

end JsProof.Test262.StringFactory.FactoryFlow

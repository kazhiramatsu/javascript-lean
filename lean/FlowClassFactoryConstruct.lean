import FlowClassFactoryInstall

/-! Reload the prototype, allocate the instance and execute the constructor with that receiver before publishing the result. -/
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

def construct (b : Build) (fn : ObjectId) : Code Unit :=
  (binding b fn).bind fun _ =>
  (heap.embed (Flow.ConstructorPair.enterPlan getter keys fn)).bind fun i =>
  (body i b.argument b.body).bind fun _ =>
    .read fun f => .write (f.next (remember b.instanceName (.object i) f.scope.heap)) (.done ())

theorem construct_iff {b fn loan f} : Runs machine (construct b fn) loan () f ↔
    loan.scope.heap.extra.read b.functionName = some (.object fn) ∧
    ∃ i y done, Strings.Factory.Entered getter keys loan.scope.heap fn i y ∧
      Applied i b.argument (loan.next y) b.body done ∧
      f = done.next (remember b.instanceName (.object i) done.scope.heap) ∧
      f.scope.heap.extra.read b.instanceName = some (.object i) := by
  rw [construct,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,name,more⟩
    obtain ⟨bound,rfl⟩ := binding_iff.mp name
    obtain ⟨i,_,enter,rest⟩ := Runs.bind_iff.mp more
    obtain ⟨y,made,rfl⟩ := heap.frame.mp enter
    obtain ⟨_,done,run,publish⟩ := Runs.bind_iff.mp rest
    rw [Runs.read_iff,Runs.write_iff] at publish
    cases publish
    exact ⟨bound,i,y,done,Flow.ConstructorPair.enter_iff.mp made,body_iff.mp run,rfl,
      StringCast.read_back ⟨done.scope.heap,[]⟩ _ _⟩
  rintro ⟨bound,i,y,done,made,run,rfl,_⟩
  exact ⟨(),loan,binding_iff.mpr ⟨bound,rfl⟩,.bind
    (heap.frame.mpr ⟨y,Flow.ConstructorPair.enter_iff.mpr made,rfl⟩)
    (.bind (body_iff.mpr run) (.read (.write .done)))⟩

end JsProof.Test262.StringFactory.FactoryFlow

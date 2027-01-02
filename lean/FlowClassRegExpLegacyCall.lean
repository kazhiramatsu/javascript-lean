import FlowClassRegExpLegacyAllocate

/-! The same projected answer is used for the binding and the
    assertions. The result may be an object or a primitive. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpLegacyMatch.FrameFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine Cell)
open StringScripts (World getter)
open StringScripts.StringFlow (fire fires)
open RegExpIterator (globalId)
open PrimitiveHome (key)
open RegExpContext (initial invoke Invoked project)
open RegExpContext.ContextFlow (allocate allocate_effect run_effect run_iff projected)
open RegExpLiteral.LiteralFlow (FreshArray observeValue observe_iff observe_effect)
variable {h t : World} {x y z : Frame} {name : Option String} {v old : Objects.Value}

open RegExpLiteral (Observed)
variable {r : Row} {i : ObjectId}

def afterCall (r : Row) (name : Option String) (v : Objects.Value) : Code Unit :=
  (save v (r.target name)).bind fun _ =>
    heap.embed (observeValue v r.call.goal)

theorem after_iff (fresh : FreshArray x.heap v) :
    Runs machine (afterCall r name v) x () z ↔
      ∃ y, Placed x.prior v x.heap (r.target name) y ∧
        Observed y.heap v r.call.goal z.heap ∧ z.prior = y.prior := by
  rw [afterCall,Runs.bind_iff]
  constructor
  · rintro ⟨_,y,wrote,rest⟩
    obtain ⟨u,obs,rfl⟩ := heap.frame.mp rest
    have valid := saved.mp wrote
    exact ⟨y,valid,(observe_iff (array_preserved fresh valid)).mp obs,rfl⟩
  rintro ⟨y,wrote,obs,prior⟩
  exact ⟨(),y,saved.mpr wrote,heap.frame.mpr ⟨z.heap,
    (observe_iff (array_preserved fresh wrote)).mpr obs,
    by cases z; dsimp only at prior; rw [prior]; rfl⟩⟩

def row (name : Option String) (r : Row) : Code Unit :=
  (fresh r).bind fun q => (invokeAt r q.1).bind fun a => afterCall r name (project r.call.method a)

theorem row_iff :
    Runs machine (row name r) x () z ↔ Step name x r z := by
  rw [row,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,ready,run⟩
    obtain ⟨rfl,rfl⟩ := fresh_iff.mp ready
    obtain ⟨a,y,hit,rest⟩ := Runs.bind_iff.mp run
    obtain ⟨call,prior⟩ := normal_iff.mp hit
    obtain ⟨u,placed,seen,finalPrior⟩ := (after_iff (projected call)).mp rest
    rw [prior] at placed
    have fresh := StringFlags.fresh ⟨x.heap,{}⟩ r.pattern.flags
    exact ⟨fresh.1,fresh.2.1,fresh.2.2.1,a,y.heap,u,call,placed,seen,finalPrior⟩
  rintro ⟨_,_,_,a,h,y,hit,wrote,seen,prior⟩
  refine ⟨_,_,fresh_iff.mpr ⟨rfl,rfl⟩,?_⟩
  exact Runs.bind_iff.mpr ⟨a,⟨x.prior,h⟩,normal_iff.mpr ⟨hit,rfl⟩,
    ((after_iff (projected hit)).mpr ⟨y,wrote,seen,prior⟩)⟩

end JsProof.Test262.RegExpLegacyMatch.FrameFlow

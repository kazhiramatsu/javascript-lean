import JModelForInAccumulateBody
import JModelForInEvalTape

/-!
Construct the initial store from the selected layout. The outer VM
produces the completion and heap before assertions inspect its output.
Stability and name uniqueness follow without assuming either at entry.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ForInAccumulateFile
open Test262 Test262.ForInAccumulate
open Values (Text)
open AsyncMachine (Ends)
open ForInAccumulateBody (actions models)

def seed : Task → ForInVisit.World
  | .grid _ rows => matrix rows
  | .constructed _ v => ⟨(factory v).nodes,{}⟩
  | .erasing plain => before plain {}

theorem seeded (task : Task) : initial task = some (seed task) := by
  cases task with
  | grid => rfl
  | constructed _ v => rw [initial,factoryHeap,initialized]; rfl
  | erasing plain => exact prepared plain

def Verified (s : Text) : ForInAccumulate.Guard → Prop
  | .contains mode qs unwanted =>
    Ends (ForInEvalTape.searches mode qs) s (true,qs) s ∧ absent s unwanted = true
  | .either x y => s = x ∨ s = y

theorem verified {s : Text} {guard : ForInAccumulate.Guard} :
    Verified s guard ↔ guard.Holds s := by
  cases guard with
  | either => exact Iff.rfl
  | contains mode qs unwanted =>
    rw [Verified,Guard.Holds,ForInEvalTape.queries,absent_iff]
    exact ⟨fun h => ⟨h.1,ForInEval.all_calls (ForInEval.success.mpr h.1),h.2⟩,
      fun h => ⟨h.1,h.2.2⟩⟩

def Evidence (p : ForInAccumulate.Program) :=
  ∃ r, ForInCarry.Reached (actions p.task) [] 10 .undef (seed p.task) (Objects.ForIn.start 0) r ∧
    r.exit = .normal (some (.text r.heap.extra.output)) ∧ Verified r.heap.extra.output p.assertions

theorem observed {p : ForInAccumulate.Program} : Evidence p ↔ Observed p := by
  constructor
  · rintro ⟨r,ran,exit,guard⟩
    obtain ⟨n,le,w⟩ := (ForInCarry.trace_iff (models _)).mp ran
    exact ⟨stable p.task,_,n,r,seeded _,le,w,w.once,exit,verified.mp guard⟩
  · rintro ⟨_,h,n,r,init,le,w,_,exit,guard⟩
    rw [seeded] at init
    cases init
    exact ⟨r,(ForInCarry.trace_iff (models _)).mpr ⟨n,le,w⟩,exit,verified.mpr guard⟩

theorem file {W Q R : Type} (sys : Flow.System W Q R) (s : W) {strict : Bool} {src : String} :
    ForInAccumulate.Pass strict src ↔
      Accepted sys s ForInAccumulate.lex ForInAccumulate.parse strict src Evidence := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,p,h,r,d⟩ => ⟨ts,p,h,r,observed.mpr d⟩,
    fun ⟨ts,p,h,r,d⟩ => ⟨ts,p,h,r,observed.mp d⟩⟩

end JsProof.JSCert.Registered.ForInAccumulateFile

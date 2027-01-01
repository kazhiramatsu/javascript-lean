import FlowClassParentDispatch
import Test262ClassSuper

/-! The ordinary Test262 probe runs the child body. Its success also
    entails a separate complete execution via the actual external
    operation, with precisely the same result and post-call heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ClassSuper.ParentFlow
open Objects (ObjectId)
open GeneratorMeta (V key str num)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain constant)
open SuperMethod.MethodFlow (Code Answer Dispatcher noCalls no_calls make)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)
open Flow.Effect (Implements)

def probe (p : Trial) : Code Unit :=
  (setup p).bind fun s =>
  insist (s.enter p) <|
    (body s p).bind fun v =>
      insist (decide (p.child.value v = num p.observed)) (.done ())

theorem probe_effect (p) :
    effect (probe p) Delete.initial = p.run.map (fun t => ((),t)) := by
  rw [probe,sequence,setup_effect,Trial.run]
  cases p.setup with
  | none => rfl
  | some s =>
    dsimp only [Option.map,Option.bind_eq_bind,Option.bind_some]
    cases s.enter p
    · rfl
    change effect (Flow.Plan.bind _ _) s.heap = _
    rw [sequence,body_effect]
    cases s.body p s.heap with
    | none => rfl
    | some r =>
      rcases r with ⟨value,t⟩
      dsimp only [Option.bind_eq_bind,Option.bind_some,guard,ite_true]
      cases decide (p.child.value value = num p.observed) <;> rfl

def external (strict : Bool) (p : Trial) : Code Answer :=
  (setup p).bind fun s =>
  insist (s.enter p) <|
    match p.child with
    | .method => invokeChild s p
    | .getter => get s p
    | .setter n .. => write s p strict n

theorem external_trace {p : Trial} {strict t} (ok : p.Passed strict t) :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (external strict p) Delete.initial)
      (Flow.VM.start (.done (.normal (num p.observed))) t) := by
  obtain ⟨s,v,prepared,found,_,action,value⟩ := ok
  rw [Flow.VM.execution_iff,external,Flow.Linear.joined]
  refine ⟨s,s.heap,?_,?_⟩
  · rw [setup_effect,prepared]; rfl
  rw [enter_iff.mpr found,← value]
  cases k : p.child with
  | method =>
    rw [k] at action
    exact called (get_iff.mpr action.1) action.2
  | getter =>
    rw [k] at action
    exact get_iff.mpr action
  | setter n arg want =>
    rw [k] at action
    exact write_iff.mpr action.1

end JsProof.Test262.ClassSuper.ParentFlow

import FlowClassParentBody
import FlowObjectAssignment
import Test262ClassSuperDispatch

/-! External access dispatches into the compiled child body.
    A method is fetched first and then called. Accessors instead use
    [[Get]] or [[Set]]. Assignment returns its right-hand value. -/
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

def childCall (s : Site) (p : Trial) : Dispatcher := fun fn self args =>
  let unsupported := Flow.Plan.done (Objects.Completion.throwValue .undef)
  if fn = s.child ∧ self = .object s.scope.self ∧ args = p.child.args then
    Flow.Linear.onBlocked
      ((body s p).bind fun v => .done (.normal (p.child.result v))) unsupported
  else unsupported

theorem calls (s p) :
    Flow.OrdinaryAccess.Dispatches machine (childCall s p) (callback s p) := by
  intro fn self args h out t
  rw [Flow.Linear.runs_iff]
  unfold childCall callback
  dsimp only
  by_cases ok : fn = s.child ∧ self = .object s.scope.self ∧ args = p.child.args
  · rw [ite_eq_left ok,ite_eq_left ok,Flow.Linear.onBlocked,effect,
      Flow.Linear.resume_effect,sequence,body_effect]
    cases s.body p h with
    | none => rfl
    | some r => cases r; rfl
  · rw [ite_eq_right ok,ite_eq_right ok]
    rfl

def get (s : Site) (p : Trial) : Code Answer :=
  Flow.OrdinaryAccess.get (childCall s p) s.scope.self p.memberKey
    (.object s.scope.self) s.heap.nodes.length

theorem get_iff {s p out t} :
    Flow.Runs machine (get s p) s.heap out t ↔
      Objects.Get (callback s p) s.heap s.scope.self p.memberKey
        (.object s.scope.self) s.heap.nodes.length (out,t) :=
  (Flow.OrdinaryAccess.get_iff (calls s p) ..).trans Objects.get_iff.symm

def write (s : Site) (p : Trial) (strict : Bool) (n : Nat) : Code Answer :=
  Flow.ObjectEffect.assign
    (.done (.normal (.object s.scope.self,str p.name)))
    (Objects.Assignment.name (assignment s p strict n))
    (fun _ => .done (.normal (num n)))
    (Flow.OrdinaryReference.assign (externalHooks s p) (childCall s p) strict)

theorem write_iff {s p strict n out t} :
    Flow.Runs machine (write s p strict n) s.heap out t ↔
      Objects.Assignment.Executes (assignment s p strict n) s.heap (out,t) := by
  have runs : Implements machine (write s p strict n)
      (Objects.Assignment.run (assignment s p strict n)) := by
    apply Flow.ObjectEffect.assignment
    · exact Implements.done _
    · exact fun _ => Implements.done _
    · exact fun raw v => Flow.OrdinaryReference.assign_iff
        (ops := externalHooks s p) (calls s p) strict raw v
  exact runs.trans Objects.Assignment.run_iff

def invokeChild (s : Site) (p : Trial) : Code Answer :=
  (get s p).bind fun
    | .normal (.object id) =>
      insist (decide (id = s.child)) <|
        childCall s p id (.object s.scope.self) []
    | _ => .blocked "missing method"

theorem called {s p out t}
    (found : Flow.Runs machine (get s p) s.heap (.normal (.object s.child)) s.heap)
    (ran : callback s p s.child (.object s.scope.self) [] s.heap = (out,t)) :
    Flow.Runs machine (invokeChild s p) s.heap out t := by
  refine Flow.Runs.bind_iff.mpr ⟨_,_,found,?_⟩
  dsimp only
  rw [decide_eq_true rfl]
  exact (calls s p s.child (.object s.scope.self) []).mpr (congrArg some ran)

end JsProof.Test262.ClassSuper.ParentFlow

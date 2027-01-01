import FlowClassSuperClosed
import FlowClassCopyFile
import Test262SuperBridge

/-! The parent observes exactly the literal allocated by its argument
    subprogram. The parent, receiver and argument identities have the
    distinct roles specified by SuperCall.Closed. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.SuperScripts.RecordFlow
open CopyScripts (Realm Entry Setup Test)
open Flow.Linear (Cell effect sequence machine runs_iff)
open Flow.Constructor (Command Models Parent)
open Objects (ObjectId)

variable {es : List Entry} {body : List Test} {bump : Nat}

def heap : Cell (RecordStore × Unit) Realm where
  get w := w.1.heap
  put w h := ({w.1 with heap := h},w.2)
  readBack _ _ := rfl
  untouched _ := rfl
  overwrite _ _ _ := rfl

abbrev Code := Command RecordStore Unit Failure

def arguments (es : List Entry) : Code ObjectId :=
  Flow.Linear.onBlocked
    ((heap.embed (CopyScripts.CopyFlow.literal es)).bind fun id => .done (.ok id))
    (.done (.error .unsupported))

theorem arguments_model (es body bump) :
    Models (arguments es) (recordCall es body bump).arguments := by
  intro s x
  rw [arguments,Flow.Linear.onBlocked,effect,Flow.Linear.resume_effect,sequence,Cell.embedded,
    CopyScripts.CopyFlow.literal_effect]
  dsimp only [heap,recordCall]
  cases CopyScripts.literal s.heap es with
  | none => rfl
  | some pair => cases pair; rfl

def parent (body : List Test) (bump : Nat) (id : ObjectId) : Code Unit :=
  Flow.Linear.onBlocked
    ((heap.embed (CopyScripts.CopyFlow.inspect id body)).bind fun _ =>
      .read fun w => .write ({w.1 with count := w.1.count + bump},w.2) (.done (.ok ())))
    (.done (.error .assertion))

theorem parent_model (es body bump) :
    Parent (recordCall es body bump) (parent body bump) := by
  intro id s x
  rw [parent,Flow.Linear.onBlocked,effect,Flow.Linear.resume_effect,sequence,Cell.embedded,
    CopyScripts.CopyFlow.inspect,effect,effect,effect,CopyScripts.CopyFlow.tests_effect]
  dsimp only [heap,recordCall]
  cases CopyScripts.runTests (CopyScripts.remember s.heap "obj" id) body <;> rfl

def compile (es : List Entry) (body : List Test) (bump n : Nat) :=
  Flow.Constructor.closed (recordCall es body bump) (arguments es) (parent body bump) n

def Invocation (h : Realm) (es : List Entry) (body : List Test) (bump n : Nat)
    (out : SuperCall.Receipt (SuperCall.Frame RecordStore) Failure SuperCall.Instance) :=
  Flow.Constructor.Trace (compile es body bump n)
    (SuperCall.start {heap := h}) () out

theorem invocation_iff {n h out} : Invocation h es body bump n out ↔
    (recordCall es body bump).Runs {heap := h} n out :=
  Flow.Constructor.closed_iff (arguments_model es body bump) (parent_model es body bump)

theorem same_object {h i t after n}
    (made : Flow.Runs machine (CopyScripts.CopyFlow.literal es) h i t)
    (seen : Flow.Runs machine (CopyScripts.CopyFlow.inspect i body) t () after) :
    Invocation h es body bump n (SuperCall.returned ⟨after,0+bump⟩ n) := by
  have created := (CopyScripts.literal_iff ..).mpr (CopyScripts.CopyFlow.builds.mp made)
  have tested := (CopyScripts.tests_iff ..).mpr (CopyScripts.CopyFlow.inspected.mp seen)
  apply invocation_iff.mpr
  apply SuperCall.Closed.success (args := i) (t := {heap := t})
  · simp only [recordCall,created]
  · simp only [recordCall,tested]

end JsProof.Test262.SuperScripts.RecordFlow

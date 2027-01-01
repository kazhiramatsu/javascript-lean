import FlowClassOrdinarySet
import FlowClassDescriptorDefine
import FlowClassLineage
import FlowClassLinearGuard
import FlowClassLinearScope
import FlowClassEvents
import FlowLinearIsolate
import Test262BoxedMethod

/-! Prepare a wrapper and read methods using the ordinary lookup
    plan. The caller is arbitrary, so the statement does not assume
    that a particular fallback getter will return the desired value. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.BoxedMethod.MethodFlow
open Objects BoxedBrand
open Values (Datum Number)
open Flow.Linear (effect sequence fetch insist emit machine isolate)
open Flow (Runs)
open PrimitiveHome (key)

abbrev Code := Flow.Linear.Code World
abbrev Hooks := Objects.Properties.Hooks State
abbrev Output := Objects.Completion Objects.Value

def hooks (call : Calls State) : Hooks := ⟨call,fun _ _ => false⟩
def quiet : Calls State := fun _ _ _ h => (.typeError,h)
def format : Format := fun _ _ => .typeError

def fire {S : Type} (call : Calls S) : Flow.OrdinaryAccess.Dispatcher S Empty Empty :=
  fun id self args => emit (call id self args)

theorem dispatches {S : Type} (call : Calls S) :
    Flow.OrdinaryAccess.Dispatches machine (fire call) call := by
  intro id self args h out t
  rw [Flow.Linear.runs_iff]
  rfl

def read {S : Type} (call : Calls S) (i : ObjectId) (name : String)
    (id : ObjectId) (fuel := 1) : Flow.Linear.Code (Heap S) Unit :=
  (Flow.OrdinaryAccess.get (fire call) i (key name) (.object i) fuel).bind fun
  | .normal (.object f) => insist (decide (f = id)) (.done ())
  | _ => .blocked "missing built-in binding"

theorem read_iff {S : Type} {call : Calls S} {i name id fuel h t} :
    Runs machine (read call i name id fuel) h () t ↔
    Get call h i (key name) (.object i) fuel (.normal (.object id),t) := by
  rw [read,Flow.Runs.bind_iff,Objects.get_iff,← Flow.OrdinaryAccess.get_iff (dispatches call)]
  constructor
  · rintro ⟨status,m,first,last⟩
    cases status with
    | normal v =>
      cases v with
      | object f =>
        obtain ⟨eq,ran⟩ := Flow.Linear.insisting.mp last
        cases of_decide_eq_true eq
        cases ran
        exact first
      | _ => cases last
    | _ => cases last
  · exact fun h => ⟨_,_,h,Flow.Linear.insisting.mpr ⟨decide_eq_true rfl,.done⟩⟩

def allocate (r : Receiver) (now : Number) : Code Unit :=
  .read fun h =>
    let (id,t) := h.allocate r.node
    insist (decide (id = freshId)) <|
    .write {t with extra := r.state now} (.done ())

theorem allocated (r now) : effect (allocate r now) initial = some ((),r.heap now) := rfl

def args (xs : List Datum) : Code (List Objects.Value) :=
  Flow.Events.compile (fun x => .done (.primitive x)) xs

theorem args_effect (xs s) :
    effect (args xs) s = some (xs.map Objects.Value.primitive,s) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold args at *
    rw [Flow.Events.compile,sequence,effect]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [sequence,ih]
    rfl

end JsProof.Test262.BoxedMethod.MethodFlow

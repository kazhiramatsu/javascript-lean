import JModelAsyncMachine
import FlowKeyedConstructionClose
import ObjectIteratorDispose

/-!
Both IteratorClose and synchronous disposal retrieve return and call it with the iterator as receiver and no arguments. The VM runs the getter first and checks callability in its post-state. The caller chooses the final completion policy.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorReturn
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment
open Assignment.Closing (Hooks returnKey)
open Flow.Linear (Code effect sequence continue_eq)
open KeyedConstruction (read read_eq dispatch)
abbrev Result := Objects.Completion Objects.Value
abbrev Returned := Objects.Completion (Option Objects.Value)
variable {S A : Type} {ops : Hooks S} {i : ObjectId} {h t : Heap S}

def optional (ops : Hooks S) (i : ObjectId) : Result → Code (Heap S) Returned
  | .throwValue e => .done (.throwValue e)
  | .typeError => .done .typeError
  | .normal (.primitive .null) | .normal (.primitive .undef) => .done (.normal none)
  | .normal (.object fn) => .read fun h =>
    if ops.callable h fn then (dispatch ops fn (.object i) []).bind fun
      | .normal v => .done (.normal (some v))
      | .throwValue e => .done (.throwValue e)
      | .typeError => .done .typeError
    else .done .typeError
  | .normal _ => .done .typeError

theorem optional_eq (ops : Hooks S) (i : ObjectId) (r : Result) (h : Heap S) :
    effect (optional ops i r) h = some (Closing.invoke ops i (r,h)) := by
  cases r with
  | normal v =>
    cases v with
    | object fn =>
      rw [optional,effect,Closing.invoke]
      cases ops.callable h fn with
      | false => rfl
      | true =>
        rw [ite_eq_left rfl,ite_eq_left rfl,sequence]
        have eval : effect (dispatch ops fn (.object i) []) h =
            some (ops.call fn (.object i) [] h) := rfl
        rw [eval]
        cases ops.call fn (.object i) [] h with
        | mk r t => cases r <;> rfl
    | primitive d => cases d <;> rfl
    | symbol => rfl
  | _ => rfl

def invoke (ops : Hooks S) (i : ObjectId) : Code (Heap S) Returned :=
  (read ops i returnKey).bind (optional ops i)

theorem invoke_eq (ops : Hooks S) (i : ObjectId) (h : Heap S) :
    effect (invoke ops i) h =
      (Objects.get ops.call h i returnKey (.object i) h.nodes.length).map (Closing.invoke ops i) := by
  rw [invoke,sequence,read_eq]
  cases Objects.get ops.call h i returnKey (.object i) h.nodes.length with
  | none => rfl
  | some r => exact optional_eq ops i r.1 r.2

theorem invoked {r : Returned} :
    Ends (invoke ops i) h r t ↔ ∃ read,
      Get ops.call h i returnKey (.object i) h.nodes.length read ∧
      Closing.invoke ops i read = (r,t) := by
  rw [relation,Flow.Linear.runs_iff,invoke_eq]
  constructor
  · intro ok
    obtain ⟨read,got,last⟩ := Assign.map_some ok
    exact ⟨read,get_iff.mpr got,last⟩
  · rintro ⟨read,got,last⟩
    rw [get_iff.mp got,Option.map_some,last]

end JsProof.JSCert.Registered.IteratorReturn

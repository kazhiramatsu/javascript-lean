import Test262TypedTransform
import FlowTypedSameStorage
import FlowTypedAnswerFile

/-! Before invoking the transform closure, read the selected primitive
via the typed exotic path. Keep the live argument vector and the
strict or sloppy binding proof for each callback. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedTransformComposition
open TypedTransform
open GeneratorMeta (V flag)
open Values (Datum)
open TypedArrayStates (Layout target targetId callbackId)
open TypedArrayFamily (Family Factory Features)
open TypedArrayIndex (Snapshot)
open Objects.TypedArrays (Element Witness)
open Objects.DataViews (Bytes History)
open ByteConversions (Column)
open TypedSpeciesDefault (fresh)
open Flow.Linear (Code effect require require_iff ask ask_iff)
open Flow (Runs)
open DataViewFlow (Trace)
variable {q : Trial} {b : TypedTransform.Body} {xs ys : Column}
  {e : Element} {le : Bool} {f : Factory} {mem : Bytes} {l : Layout} {n : Nat}
  {a : Snapshot} {x y : Datum} {v : V} {i : Nat} {s t : History} {w : Witness}
  {mapped : Bool} {area : Area} {p : TypedTransform.Program}
open Flow.Linear (fetch)
open Flow.Linear.Query (eval)

def response (x : Datum) : TypedTransform.Body → Code Unit V
  | .constant y => .done y
  | .arg => .done (.primitive x)
  | .above d =>
    match x,d with
    | .number a,.number b => .done (flag (b.lt a))
    | .big a,.big b => .done (flag (decide (b < a)))
    | _,_ => .blocked "no common ordered domain"
  | .times d =>
    match x,d with
    | .number a,.number b => fetch (ObjectBox.numeric true a b) fun z => .done (.primitive (.number z))
    | .big a,.big b => .done (.primitive (.big (a*b)))
    | _,_ => .blocked "no common multiplicative domain"

theorem response_eq (x : Datum) (b : TypedTransform.Body) :
    eval (response x b) = b.apply x := by
  cases b with
  | arg | constant => rfl
  | above d => cases x <;> cases d <;> rfl
  | times d =>
    cases x <;> cases d <;> try rfl
    rename_i a b
    rw [response,TypedTransform.Body.apply]
    cases ObjectBox.numeric true a b <;> rfl

def call (a : Snapshot) (mapped : Bool) (b : TypedTransform.Body) (i : Nat) (x : Datum) :
    Code Unit V :=
  (TypedStorage.probe a i).bind fun d =>
    require (d = x) <|
      require ((plan a mapped b).loop.callFor (plan a mapped b).loop.begin i (.primitive d) =
        some (args a i d)) (response d b)

theorem call_iff : Trace (call a mapped b i x) () v () ↔ Called a mapped b i x v := by
  rw [call,Trace,Flow.VM.execution_iff,Runs.bind_iff]
  constructor
  · rintro ⟨d,⟨⟩,probe,checked⟩
    obtain ⟨rfl,send⟩ := require_iff.mp checked
    have reply := Flow.Linear.Query.trace.mp (Flow.VM.execution_iff.mpr (require_iff.mp send).2)
    rw [response_eq] at reply
    exact called mapped (TypedStorage.probe_iff.mp (Flow.VM.execution_iff.mpr probe)) reply
  · intro old
    have applied := old.invoked TypedStorage.empty
    change (b.apply x >>= fun y => some (Objects.Completion.normal y,TypedStorage.empty)) =
      some (.normal v,TypedStorage.empty) at applied
    obtain ⟨u,eq,hit⟩ := Objects.Assign.bind_some_iff.mp applied
    cases hit
    refine ⟨x,(),Flow.VM.execution_iff.mp (TypedStorage.probe_iff.mpr old.read),
      require_iff.mpr ⟨rfl,require_iff.mpr ⟨old.actual _,?_⟩⟩⟩
    rw [← Flow.VM.execution_iff,Flow.Linear.Query.trace,response_eq]
    exact eq

end JsProof.Test262.TypedTransformComposition

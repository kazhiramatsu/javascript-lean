import FlowClassEditEnds
import FlowClassEditWalk
import FlowTypedAnswerFile
import Test262TypedAnswerBool

/-! A zero-argument unshift still writes length through the array
length descriptor algorithm. Use the shared array-edit VM and
preserve the explicit resize entry in its journal. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedAnswerBoolComposition
open TypedAnswerBool
open Objects.ArrayCallback (indexValue)
open Objects.ArrayEnds (insert)
open Objects.ArrayEnds.Unchanged (Returned)
open Flow.Linear (Code machine effect require fetch)
open DataViewFlow (Trace)
open Flow (Runs)
variable {p : TypedAnswerBool.Program} {h : Objects.Heap Unit} {i n : Nat}
open Flow.EditSchedule (Methods Models ends ends_iff walk walked)
open Flow.ObjectEffect (lift atomic)
open Flow.Linear (lookup)
open Objects.ArrayEnds.Unchanged (ops write)

def put (i : Nat) (key : Objects.Key) (value : Objects.Value) :
    Code (Objects.Heap Unit) (Objects.Completion Unit) :=
  .read fun h => fetch (h.node i) fun obj =>
    fetch (Objects.Arrays.lengthOf obj) fun pair =>
      match pair, value with
      | (k,true),.primitive (.number x) =>
        require (key = Objects.Assign.lengthKey) <|
          require (Objects.Arrays.fromNumber obj k true {} x = some (true,obj)) (.done (.normal ()))
      | _,_ => .blocked "no writable length"

theorem put_eq (i key value h) : effect (put i key value) h = write h i key value := by
  rw [put,effect,Flow.Linear.lookup,write]
  apply Flow.Linear.continue_eq
  intro obj
  rw [Flow.Linear.lookup]
  apply Flow.Linear.continue_eq
  rintro ⟨k,writable⟩
  cases writable
  · rfl
  cases value with
  | primitive d =>
    cases d with
    | number x =>
      dsimp only
      by_cases len : key = Objects.Assign.lengthKey
      · by_cases ok : Objects.Arrays.fromNumber obj k true {} x = some (true,obj)
        · rw [require,ite_eq_left len,require,ite_eq_left ok,ite_eq_left (And.intro len ok)]
          rfl
        · rw [require,ite_eq_left len,require,ite_eq_right ok,
            ite_eq_right (fun h => ok (And.right h))]
          rfl
      · rw [require,ite_eq_right len,ite_eq_right (fun h => len (And.left h))]
        rfl
    | _ => rfl
  | _ => rfl

def edits : Methods Unit Empty Empty where
  base := {
    box := fun v => lift fun h => (ops noCall).base.box h v
    get := fun i key => TypedIntrinsic.read noCall i key 1
    has := fun i key => lift fun h => (ops noCall).base.has h i key
    convert := fun v => lift fun h => (ops noCall).base.convert h v }
  allocate i n := lift fun h => (ops noCall).allocate h i n
  create i k v := lift fun h => (ops noCall).create h i k v
  put := put
  erase i key := lift fun h => (ops noCall).erase h i key

theorem edits_model : Models machine edits (ops noCall) := by
  refine ⟨⟨fun v => atomic (fun h => (ops noCall).base.box h v),?_,
    fun i k => atomic (fun h => (ops noCall).base.has h i k),
    fun v => atomic (fun h => (ops noCall).base.convert h v)⟩,
    fun i n => atomic (fun h => (ops noCall).allocate h i n),
    fun i k v => atomic (fun h => (ops noCall).create h i k v),?_,
    fun i k => atomic (fun h => (ops noCall).erase h i k)⟩
  · intro i key h out t
    rw [edits,TypedIntrinsic.read_iff,Objects.get_iff]
    rfl
  · intro i key v h out t
    rw [edits,Flow.Linear.runs_iff,put_eq]
    rfl

def Unshift (h : Objects.Heap Unit) (i n : Nat) :=
  Trace (ends edits .unshift (.object i) []) h (.normal (insert i n 0 [])) h ∧
  Trace (walk edits (insert i n 0 []).script) h ⟨.normal (),h,[.resize i n]⟩ h ∧
  (insert i n 0 []).answer = indexValue n

theorem unshift_iff : Unshift h i n ↔ Returned noCall h i n := by
  rw [Unshift]
  exact ⟨fun ⟨first,steps,len⟩ =>
    ⟨(ends_iff edits_model _ _ _).mp (Flow.VM.execution_iff.mp first),
     ((walked edits_model).mp steps).1,len⟩,
    fun old => ⟨Flow.VM.execution_iff.mpr ((ends_iff edits_model _ _ _).mpr old.ready),
      (walked edits_model).mpr ⟨old.assigned,rfl⟩,old.length⟩⟩

end JsProof.Test262.TypedAnswerBoolComposition

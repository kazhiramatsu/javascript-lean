import FlowTypedInputCellsPort
import FlowClassOrdinarySet

/-! Successful initial assignments carry their resulting heap forward.
Each successful prefix writes exactly one cell per accepted scalar,
including when the element conversion has many possible NaN encodings. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedInputCellsComposition
open TypedInputCells
open TypedStaticGate.Id (src)
open TypedInput (request)
open Objects.TypedArrays.Static (End)
open Objects.TypedArrays.ObjectInput (shared)
open Objects.TypedArrays (Element)
open TypedArrayFamily (Factory Features Visits)
open Flow.Linear (Code machine effect sequence fetch require require_iff)
open Flow (Runs)
open DataViewFlow (Trace)
open GeneratorMeta (V key num)
open ByteConversions (Column)
variable {p : TypedInputCells.Program} {e : Element} {h t : Memory}
  {out : End TypedInputCells.State} {i : Nat} {big : Bool} {cb : Objects.Calls TypedInputCells.State}
open TypedIntrinsic (dispatch dispatches)
open TypedArrayIndex (Snapshot)
open Objects.DataViews (Encoding replay Admits Update zeros)
variable {id : Nat} {k : Objects.Key} {v self : V}
  {a : Place} {raw decoded : Column} {test : Bool}

def assign (cb : Objects.Calls TypedInputCells.State) (id : Nat)
    (k : Objects.Key) (v self : V) : Code Memory Unit :=
  .read fun h =>
    (Flow.OrdinaryAccess.set (dispatch cb) id k v self h.nodes.length).bind fun
      | .normal true => .done ()
      | _ => .blocked "source write did not succeed"

theorem assign_iff : Trace (assign cb id k v self) h () t ↔
    Objects.Set cb h id k v self h.nodes.length (.normal true,t) := by
  rw [assign,Trace,Flow.VM.execution_iff,Runs.read_iff,Runs.bind_iff,
    Objects.set_iff,← Flow.OrdinaryAccess.set_iff (dispatches cb)]
  constructor
  · rintro ⟨answer,_,hit,last⟩
    cases answer with
    | normal b => cases b <;> cases last; exact hit
    | _ => cases last
  · exact fun hit => ⟨.normal true,t,hit,.done⟩

def seed (i : Nat) :=
  assign call src (Objects.Assign.indexKey i) (.primitive (.big 0)) (.object src)

def prepare (p : TypedInputCells.Program) : Code Memory Unit :=
  if p.initialized then (seed 0).bind fun _ => seed 1 else .done ()

theorem prepare_iff : Trace (prepare p) (initial p) () h ↔ Prepared p h := by
  rw [prepare,Prepared]
  cases p.initialized with
  | false => exact ⟨fun ran => by cases Flow.VM.execution_iff.mp ran; rfl,
      fun eq => by cases eq;exact .refl⟩
  | true =>
    rw [Trace,Flow.VM.execution_iff,ite_eq_left rfl,Runs.bind_iff,ite_eq_left rfl]
    constructor
    · rintro ⟨⟨⟩,t,one,two⟩
      exact ⟨t,assign_iff.mp (Flow.VM.execution_iff.mpr one),
        assign_iff.mp (Flow.VM.execution_iff.mpr two)⟩
    · rintro ⟨t,one,two⟩
      exact ⟨(),t,Flow.VM.execution_iff.mp (assign_iff.mpr one),
        Flow.VM.execution_iff.mp (assign_iff.mpr two)⟩

def Image (a : Place) (e : Element) (raw decoded : Column) :=
  ∀ le, ∃ log, TypedStorage.Stored (a.view e) le a.count raw decoded [] log ∧
    Admits Update.word log ∧
    ∀ (pick : Encoding) j, raw.length ≤ j →
      (Snapshot.mk (a.view e) le (replay pick log)).value j =
        (Snapshot.mk (a.view e) le zeros).value j

theorem image_iff : Image a e raw decoded ↔ Stored a e raw decoded :=
  forall_congr' fun _ => exists_congr fun _ => and_congr TypedStorage.stored_iff Iff.rfl

theorem raised_iff : raised test out = true ↔ Raised test out := by
  refine ⟨caught,?_⟩
  cases test with
  | false => exact fun ok => decide_eq_true ok
  | true =>
    rintro ⟨id,found,err,kind⟩
    rw [raised,ite_eq_left rfl,found]
    exact decide_eq_true ⟨err,kind⟩

end JsProof.Test262.TypedInputCellsComposition

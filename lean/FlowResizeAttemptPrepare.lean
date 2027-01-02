import FlowResizeAttemptStorage

/-! View validation and map happen against the entry record. The
filter length depends on the completed trail. A missing selected
value is stored as NaN on floating formats and zero on integer formats. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeAttempts
open IteratorAttempt
open IteratorResizeCallback (Memory)
open Objects.ArrayCallback (Trail Invocation)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Flow.Callback
open Flow.Linear (Code effect require require_iff)
open Flow (Runs)
variable {q : Request} {env : IteratorAttempt.Assignments} {z w : Trail Source}
  {u v : Trail TypedRABAttempt.State} {a b other shrunk : Bool}
open TypedRABCallback (Creates validated)
open TypedSpeciesDefault (expose fresh)
open Flow.TypedValidation (enter enter_iff)
open DataViewFlow (Trace)
open TypedSetStoreComposition (assertResult assert_iff)
open TypedArrayFactoryComposition (required followed)
open ResizeClosure (create create_iff store store_iff whenTrue when_iff)
open TypedRABAttempt (Encodes stored floating BytesRead)
variable {e : Element} {s t : Block} {le : Bool} {xs : List Values.Datum}

def prepare (q : Request) (e : Element) (s : Block) : Code Unit Unit :=
  let w := tracking.record e s
  (assertResult (Flow.TypedValidation.enter (expose w) (fun _ => w.capacity) (.object w.id)) (.normal w)).bind fun _ =>
    require (w.length = some q.size) (whenTrue (q.method = .map) (create w q.size false))

theorem prepare_iff : Trace (prepare q e s) () () () ↔
    let w := tracking.record e s
    (validated w = .normal w ∧ w.length = some q.size) ∧
      (q.method = .map → Creates w q.size false) := by
  rw [prepare]
  dsimp only
  rw [followed,assert_iff,required,when_iff]
  exact ⟨fun ⟨brand,len,send⟩ => ⟨⟨enter_iff.mp brand,len⟩,fun map => create_iff.mp (send map)⟩,
    fun ⟨⟨brand,len⟩,make⟩ => ⟨enter_iff.mpr brand,len,fun map => create_iff.mpr (make map)⟩⟩

def encoded (e : Element) (xs : List Values.Datum) :=
  ∀ x ∈ xs, Encodes e x (stored (floating e) x)

def finish (q : Request) (e : Element) (t : Block) (le : Bool) (xs : List Values.Datum) :
    Code Unit Unit :=
  let output := xs.map (stored (floating e))
  (whenTrue (q.method = .filter) (create (tracking.record e t) xs.length false)).bind fun _ =>
    require ((fresh e xs.length).length = some output.length) (store e le xs.length output)

theorem finish_iff : (Trace (finish q e t le xs) () () () ∧ encoded e xs) ↔
    (q.method = .filter → Creates (tracking.record e t) xs.length false) ∧
    BytesRead e le xs := by
  rw [finish,BytesRead]
  dsimp only
  rw [followed,when_iff,required,store_iff]
  exact ⟨fun ⟨⟨make,len,_,written⟩,valid⟩ =>
    ⟨fun h => create_iff.mp (make h),valid,len,written⟩,
    fun ⟨make,valid,len,written⟩ =>
      ⟨⟨fun h => create_iff.mpr (make h),len,List.length_map _,written⟩,valid⟩⟩

end JsProof.Test262.ResizeAttempts

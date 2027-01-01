import FlowDataViewAlias
import Test262DataViewByteAccess

/-!
Lift scope plans into the extended world without replacing method
tables or the write history. Factories allocate the receiving object
before its method, then attach the captured primitive to that method.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DataViewBytesComposition
open Objects Objects.DataViews Flow.Linear DataViewBytes
open DataViewFlow (Trace scriptPlan)
open DataViewRange (State Hook)
variable {h t u : World} {s : State} {act : DataViewBytes.Action} {event : Event} {out : Option Event}
  {xs ys p : DataViewBytes.Program} {es pre post : List Event} {strict : Bool}
  {source : DataViewBytes.Source} {a : Access} {w : Update} {v : V}


def scope : Projection State World :=
  projection World.scope (fun w s => {w with scope := s})
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def inside {A : Type} (x : Code State A) : Code World A := scope.lift id x

theorem inside_eq {A : Type} (x : Code State A) (h : World) :
    effect (inside x) h = (effect x h.scope).map (fun pair => (pair.1,{h with scope := pair.2})) :=
  lift_eq scope id x h

theorem frame {A : Type} {x : Code State A} {answer : A}
    (ran : Trace (inside x) h answer t) :
    Trace x h.scope answer t.scope ∧ t.methods = h.methods ∧ t.writes = h.writes := by
  obtain ⟨nested,same⟩ := (lift_trace scope).mp ran
  have table := congrArg World.methods same.symm
  have writes := congrArg World.writes same.symm
  exact ⟨nested,table,writes⟩

def create (name : String) (key : Hook) (ret : SearchScripts.Scalar) : Code State Method :=
  .read fun s => insist (s.heap.lookup name).isNone
    (fetch ret.eval fun value =>
      (DataViewFlow.heap.lift id (DataViewFlow.allocate .plain)).bind fun obj =>
      (DataViewFlow.heap.lift id (DataViewFlow.allocate .function)).bind fun _ =>
      (DataViewFlow.heap.lift id (DataViewFlow.assignName name obj)).bind fun _ =>
        .done ⟨s.heap.next,key,value⟩)

theorem create_eq (name : String) (key : Hook) (ret : SearchScripts.Scalar) (s : State) :
    effect (create name key ret) s = factory s name key ret := by
  rw [create,effect,Flow.Linear.test,factory]
  apply continue_eq
  intro
  apply lookup_eq
  intro
  rfl

def register (name : String) (key : Hook) (ret : SearchScripts.Scalar) : Code World Unit :=
  (inside (create name key ret)).bind fun method =>
    .read fun h => .write {h with methods := method::h.methods} (.done ())

theorem registered (name : String) (key : Hook) (ret : SearchScripts.Scalar) (h : World) :
    Flow.Linear.store (register name key ret) h = do
      let (method,s) ← factory h.scope name key ret
      return {h with scope := s,methods := method::h.methods} := by
  rw [register,store_bind,inside_eq,create_eq]
  cases factory h.scope name key ret with
  | none => rfl
  | some pair => cases pair; rfl

end JsProof.Test262.DataViewBytesComposition

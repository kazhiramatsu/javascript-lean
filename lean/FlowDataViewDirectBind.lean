import FlowDataViewDirectCall

/-!
A successful initializer installs its name in the resulting scope.
Poisoned coercions and primitive-returning methods register code for
later calls. Failure of the declaration check prevents evaluation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DataViewDirectComposition
open Objects Objects.DataViews Flow.Linear DataViewDirect
open DataViewRange (State)
open DataViewBytes (World Offset)
open DataViewFlow (Trace)
open DataViewBytesComposition (inside inside_eq)
open TypedArrayBrands (V)
variable {h t u : World} {r : Request} {args : Operands} {item : Statement} {event : Event}
  {xs ys p : DataViewDirect.Program} {log : List Event} {strict : Bool}


def setName (name : String) (value : V) : Code World Unit :=
  inside (DataViewFlow.heap.lift id (DataViewFlow.assignName name value))

def declare (name : String) (freshName : Bool) (init : Init) : Code World Unit :=
  .read fun h => Flow.Linear.require ((h.scope.heap.lookup name).isNone = freshName) <|
    match init with
    | .empty => setName name .undef
    | .base b => (inside (base b)).bind (setName name)
    | .int8 =>
      let id := (h.scope.heap.withBuffer .int8 0).next
      .write {h with scope.heap := int8 h.scope.heap} (setName name (.object id))
    | .poison key => inside (DataViewFlow.bindVar name (.poisoned key) freshName)
    | .method key ret => DataViewBytesComposition.register name key ret

theorem declare_eq (name : String) (freshName : Bool) (init : Init) (h : World) :
    Flow.Linear.store (declare name freshName init) h = DataViewDirect.bind h name freshName init := by
  rw [declare,store_read,store_require,DataViewDirect.bind.eq_def]
  apply continue_eq
  intro
  cases init with
  | empty | int8 => rfl
  | base b =>
    dsimp only
    rw [store_bind,inside_eq,base_eq]
    cases b.eval h.scope with
    | none => rfl
    | some pair => cases pair; rfl
  | poison key =>
    dsimp only
    rw [Flow.Linear.store,inside_eq,store_effect,DataViewFlow.bind_eq]
    cases h.scope.bind name (.poisoned key) freshName <;> rfl
  | method key ret => exact DataViewBytesComposition.registered name key ret h

theorem declared {name : String} {freshName : Bool} {init : Init} :
    Trace (declare name freshName init) h () t ↔ DataViewDirect.bind h name freshName init = some t := by
  rw [Trace,store_trace,declare_eq]

end JsProof.Test262.DataViewDirectComposition

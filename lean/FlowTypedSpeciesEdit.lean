import FlowTypedSpeciesAccessor
import FlowLinearChange

/-! Evaluate the base of a constructor edit before setting a data
property or installing an accessor on the resolved object. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedSpeciesComposition
open TypedSpecies
open Objects (Heap Object Key Descriptor)
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Species (Arguments Produced)
open TypedArrayFamily (Factory Features Visits visits_iff)
open TypedArrayIndex (Prepared)
open Flow.Linear (machine expansion effect fetch require)
open GeneratorMeta (V)
variable {k : Element} {f : Factory} {le : Bool}
  {mem : Objects.DataViews.Bytes} {h t : Memory}

def modify (id : Nat) : Edit → Code Unit
  | .write site value =>
    (Flow.OrdinaryAccess.set fire id site.key value (.object id) 4).bind fun answer =>
      require (answer = .normal true) (.done ())
  | .getter site abrupt => .read fun s =>
    fetch (s.node id) fun obj =>
      fetch (Objects.Properties.define obj site.key (fields abrupt)) fun next =>
        .write (s.setNode id next) (.done ())

theorem modify_iff {id : Nat} {x : Edit} :
    Flow.Runs machine (modify id x) h () t ↔ Applied h id x t := by
  cases x with
  | write site value =>
    rw [modify,Flow.Runs.bind_iff]
    constructor
    · rintro ⟨_,_,wrote,checked⟩
      obtain ⟨rfl,done⟩ := Flow.Linear.require_iff.mp checked
      cases done
      exact .write (Objects.set_iff.mpr
        ((Flow.OrdinaryAccess.set_iff dispatches _ _ _ _ _).mp wrote))
    · intro ok
      cases ok with
      | write step =>
        exact ⟨_,_,(Flow.OrdinaryAccess.set_iff dispatches _ _ _ _ _).mpr
          (Objects.set_iff.mp step),Flow.Linear.require_iff.mpr ⟨rfl,.done⟩⟩
  | getter site abrupt =>
    rw [modify,Flow.Linear.store_iff,Flow.Linear.store_read,Flow.Linear.store_fetch]
    constructor
    · intro ran
      obtain ⟨obj,hit,more⟩ := Objects.Assign.bind_some_iff.mp ran
      rw [Flow.Linear.store_fetch] at more
      obtain ⟨next,applied,last⟩ := Objects.Assign.bind_some_iff.mp more
      cases last
      exact .getter hit (Objects.Properties.define_iff.mp applied)
    · intro ok
      cases ok with
      | getter hit applied =>
        rw [hit]
        dsimp only [Option.bind_eq_bind,Option.bind]
        rw [Flow.Linear.store_fetch,Objects.Properties.define_iff.mpr applied]
        rfl

def edit (x : Edit) : Code Unit := (locate x.site).bind fun id => modify id x

theorem edit_iff {x : Edit} :
    Flow.Runs machine (edit x) h () t ↔ Changed h x t := by
  rw [edit,Flow.Runs.bind_iff]
  exact ⟨fun ⟨i,u,r,m⟩ => ⟨ordinary_key _,i,u,locate_iff.mp r,modify_iff.mp m⟩,
    fun ⟨_,i,u,r,m⟩ => ⟨i,u,locate_iff.mpr r,modify_iff.mpr m⟩⟩

end JsProof.Test262.TypedSpeciesComposition

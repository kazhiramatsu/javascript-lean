import FlowTypedSpeciesEdit
import Test262TypedSpeciesRegionArgsCapture

/-! Install the custom constructor by two ordinary writes. On the
resulting heap, ordinary Get must resolve the constructor's prototype
before a fresh receiver can be allocated at the expected address. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedSpeciesRegistration
open TypedSpecies (Memory Began Failure original initial)
open TypedSpecies (customId resultId projected ops selection sourceBuffer outputBuffer)
open TypedSpeciesRegionArgs
open Objects.TypedArrays (validate)
open Objects.DataViews (Bytes)
open Objects.SpeciesConstructor (Selected)
open TypedSpeciesComposition (Code fire dispatches edit edit_iff)
open Objects (Heap Object Key Descriptor)
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Species (Arguments Produced)
open TypedArrayFamily (Factory Features Visits visits_iff)
open TypedArrayIndex (Prepared)
open Flow.Linear (machine expansion effect fetch require)
open GeneratorMeta (V)
variable {a : TypedSpecies.Input} {k : Element} {f : Factory} {le : Bool}
  {mem : Objects.DataViews.Bytes} {h t : Memory}
open Objects.ArrayCallback (Trail)
open TypedCallback (Log Call)


def registration : Code Unit :=
  (edit (.write .own (.object 3))).bind fun _ =>
    edit (.write .species (.object customId))

def prepare : Code Unit :=
  (Flow.SpeciesSelection.select selection fire 0).bind fun called =>
    require (called = .normal customId) <|
      (Flow.OrdinaryAccess.get fire customId (GeneratorMeta.key "prototype")
        (.object customId) stored.nodes.length).bind fun proto =>
      require (proto = .normal (.object protoId)) <|
        .read fun s => require (s.node receiverId = none ∧
          (s.allocate {prototype := some protoId}).1 = receiverId) (.done ())

def Registered :=
  Flow.VM.Trace expansion (Flow.VM.start registration base) (Flow.VM.start (.done ()) stored) ∧
  Flow.VM.Trace expansion (Flow.VM.start prepare stored) (Flow.VM.start (.done ()) stored)

theorem registered_iff : Registered ↔ Installed := by
  constructor
  · rintro ⟨ran,more⟩
    rw [Flow.VM.execution_iff,registration,Flow.Runs.bind_iff] at ran
    obtain ⟨⟨⟩,mid,wrote,registered⟩ := ran
    have eq := (Prod.mk.inj (Option.some.inj ((Flow.Linear.runs_iff.mp wrote).symm.trans
      (Flow.Linear.runs_iff.mp (edit_iff.mpr installed.assigned))))).2
    subst mid
    rw [Flow.VM.execution_iff,prepare,Flow.Runs.bind_iff] at more
    obtain ⟨_,chosen,select,checked⟩ := more
    obtain ⟨rfl,later⟩ := Flow.Linear.require_iff.mp checked
    have hit := Objects.SpeciesConstructor.run_iff.mp
      ((Flow.SpeciesSelection.select_iff (ops := selection) dispatches 0).mp select)
    have same := (Prod.mk.inj (Objects.SpeciesConstructor.unique hit installed.chosen)).2
    subst chosen
    obtain ⟨_,_,_,post⟩ := Flow.Runs.bind_iff.mp later
    obtain ⟨_,inspect⟩ := Flow.Linear.require_iff.mp post
    obtain ⟨⟨fresh,index⟩,done⟩ := Flow.Linear.require_iff.mp (Flow.Runs.read_iff.mp inspect)
    cases done
    exact ⟨edit_iff.mp wrote,edit_iff.mp registered,hit,installed.prototype,fresh,index⟩
  · intro ok
    constructor
    · exact Flow.VM.execution_iff.mpr (Flow.Runs.bind_iff.mpr
        ⟨(),holder,edit_iff.mpr ok.assigned,edit_iff.mpr ok.registered⟩)
    · refine Flow.VM.execution_iff.mpr (Flow.Runs.bind_iff.mpr
        ⟨_,_,(Flow.SpeciesSelection.select_iff (ops := selection) dispatches 0).mpr
          (Objects.SpeciesConstructor.run_iff.mpr ok.chosen),Flow.Linear.require_iff.mpr ⟨rfl,?_⟩⟩)
      exact Flow.Runs.bind_iff.mpr
        ⟨_,_,(Flow.OrdinaryAccess.get_iff dispatches _ _ _ _).mpr
          (Objects.get_iff.mp (ok.prototype TypedSpecies.call)),
          Flow.Linear.require_iff.mpr ⟨rfl,.read (Flow.Linear.require_iff.mpr
            ⟨⟨ok.fresh,ok.identity⟩,.done⟩)⟩⟩

end JsProof.Test262.TypedSpeciesRegistration

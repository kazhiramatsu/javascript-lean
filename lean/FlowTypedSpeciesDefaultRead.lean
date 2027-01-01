import FlowTypedSpeciesDefaultMethod
import FlowTypedSpeciesEdit
import Test262TypedSpeciesDefault

/-! Fresh and shared prototypes, getter counters and constructor identity
are checked on the current heap, never on a reset copy of the input. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedSpeciesDefaultComposition
open TypedSpecies (Memory Began Failure original initial)
open TypedSpeciesDefault
open TypedSpeciesComposition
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
variable {u z : Loop}
open ByteConversions (Column)
open Objects.DataViews (zeros Bytes)
variable {d : Values.Datum} {op : TypedSpecies.Op} {xs : Column} {w : Witness}
open TypedSpecies (resultId)
open Objects.SpeciesConstructor (ctorKey)

theorem fetch_iff {A B : Type} {r : Option A} {next : A → Code B} {answer : B} :
    Flow.Runs machine (fetch r next) h answer t ↔ ∃ x, r = some x ∧
      Flow.Runs machine (next x) h answer t := by
  cases r with
  | none =>
    constructor
    · intro bad; cases bad
    · rintro ⟨_,bad,_⟩; cases bad
  | some x =>
    constructor
    · intro run; exact ⟨_,rfl,run⟩
    · rintro ⟨_,eq,ran⟩; cases eq; exact ran

def prototype : Code Unit := .read fun s =>
  fetch (s.node 0) fun src => fetch (s.node resultId) fun dst =>
    require (dst.prototype = src.prototype) (.done ())

theorem prototype_iff :
    Flow.Runs machine prototype h () t ↔ Action a k f le mem h .prototype t := by
  rw [prototype,Flow.Runs.read_iff,fetch_iff]
  constructor
  · rintro ⟨src,first,more⟩
    obtain ⟨dst,last,check⟩ := fetch_iff.mp more
    obtain ⟨eq,done⟩ := Flow.Linear.require_iff.mp check
    cases done
    exact .proto first last eq
  · intro ran
    cases ran with
    | proto first last eq =>
      exact ⟨_,first,fetch_iff.mpr ⟨_,last,Flow.Linear.require_iff.mpr ⟨eq,.done⟩⟩⟩

def property (expected : Option V) : Code Unit :=
  (Flow.OrdinaryAccess.get fire resultId ctorKey (.object resultId) 4).bind fun
    | .normal value => require (expected.getD value = value) (.done ())
    | _ => .blocked "expected a normal property access"

theorem property_iff {expected : Option V} :
    Flow.Runs machine (property expected) h () t ↔ Action a k f le mem h (.property expected) t := by
  rw [property,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨result,s,get,last⟩
    cases result with
    | throwValue | typeError => cases last
    | normal value =>
      obtain ⟨ok,done⟩ := Flow.Linear.require_iff.mp last
      cases done
      exact .property (Objects.get_iff.mpr
        ((Flow.OrdinaryAccess.get_iff dispatches _ _ _ _).mp get)) ok
  · intro ran
    cases ran with
    | property found ok =>
      exact ⟨_,_,(Flow.OrdinaryAccess.get_iff dispatches _ _ _ _).mpr (Objects.get_iff.mp found),
        Flow.Linear.require_iff.mpr ⟨ok,.done⟩⟩

end JsProof.Test262.TypedSpeciesDefaultComposition

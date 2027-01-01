import FlowTypedSpeciesDefaultRead
import FlowTypedSpeciesSeries

/-! Commands share one constructor heap. A reset only changes the
counter. It neither removes a getter nor clears the invocation log. -/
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

def command (a : TypedSpecies.Input) (k : Element) (f : Factory) (le : Bool) (mem : Bytes) :
    Cmd → TypedSpeciesComposition.Task Unit
  | .run op => method a k f le mem op
  | .setup e => direct (edit e)
  | .counter n => direct (.read fun s => require (s.extra.counter = n) (.done ()))
  | .reset n => direct (Flow.Linear.modify fun s => reset s n)
  | .prototype => direct prototype
  | .property expected => direct (property expected)

theorem command_iff {cmd : Cmd} (ready : Prepared a.sample k f le mem) :
    Flow.Runs vm (command a k f le mem cmd) (h,u) () (t,z) ↔
      Action a k f le mem h cmd t ∧ u = z := by
  cases cmd with
  | run =>
    rw [command,method_iff ready]
    constructor
    · exact fun ⟨ok,same⟩ => ⟨.ran ok,same⟩
    · rintro ⟨ok,same⟩; cases ok with | ran step => exact ⟨step,same⟩
  | setup e =>
    rw [command,direct_iff,edit_iff]
    constructor
    · exact fun ⟨ok,same⟩ => ⟨.edit ok,same⟩
    · rintro ⟨ok,same⟩; cases ok with | edit ran => exact ⟨ran,same⟩
  | counter n =>
    rw [command,direct_iff,Flow.Runs.read_iff,Flow.Linear.require_iff]
    constructor
    · rintro ⟨⟨ok,done⟩,same⟩; cases done; exact ⟨.count ok,same⟩
    · rintro ⟨ok,same⟩; cases ok with | count hit => exact ⟨⟨hit,.done⟩,same⟩
  | reset n =>
    rw [command,direct_iff,Flow.Linear.store_iff,Flow.Linear.modify_eq]
    constructor
    · rintro ⟨eq,same⟩; cases eq; exact ⟨.resetCount,same⟩
    · rintro ⟨ok,same⟩; cases ok; exact ⟨rfl,same⟩
  | prototype => rw [command,direct_iff,prototype_iff]
  | property => rw [command,direct_iff,property_iff]

end JsProof.Test262.TypedSpeciesDefaultComposition

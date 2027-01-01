import FlowTypedSpeciesOutput
import FlowTypedSpeciesWrites
import Test262TypedSpeciesDefaultRun

/-! The map handler first performs content conversion and checks its
output cursor. The materialized destination uses the very values
emitted by this traversal. -/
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

def map (a : TypedSpecies.Input) (k : Element) (f : Factory) (le : Bool)
    (mem : Bytes) (d : Values.Datum) :=
  Output.emit a k f le mem .map (TypedSpecies.constant .map d) (mapper a d)

theorem map_iff (ready : Prepared a.sample k f le mem) :
    Flow.Runs vm (map a k f le mem d) (h,u) xs (t,z) ↔ Mapped a d k f le mem xs ∧ h = t ∧ u = z := by
  have supported := TypedCallbackComposition.supported (p := a.base)
    ready false (TypedSpecies.constant .map d)
  have ok : Flow.Callback.Typed.Supports (TypedCallbackComposition.respond false)
      (TypedSpecies.constant .map d) (TypedCallbackComposition.read a.base k f le mem)
      (mapper a d) := ⟨supported.receiver,supported.function⟩
  exact Output.emit_iff ok rfl

def put (w : Witness) (le : Bool) (xs : Column) : TypedSpeciesComposition.Task Unit :=
  direct <| (Flow.Linear.isolate zeros (transfer w le 0 xs)).bind fun _ => .done ()

theorem put_iff : Flow.Runs vm (put w le xs) (h,u) () (t,z) ↔
    (∃ bytes, Writes w le 0 xs zeros bytes) ∧ h = t ∧ u = z := by
  rw [put,direct_iff,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟩,bytes⟩,_,ran,last⟩,same⟩
    cases last
    obtain ⟨transfer,eq⟩ := Flow.Linear.isolate_iff.mp ran
    exact ⟨⟨bytes,matches_image transfer (TypedFill.identical _) (fun _ => rfl)⟩,eq,same⟩
  · rintro ⟨⟨bytes,written⟩,rfl,rfl⟩
    obtain ⟨actual,ran,_⟩ := realizes written (TypedFill.identical _)
    exact ⟨⟨((),actual),h,Flow.Linear.isolate_iff.mpr ⟨ran,rfl⟩,.done⟩,rfl⟩

end JsProof.Test262.TypedSpeciesDefaultComposition

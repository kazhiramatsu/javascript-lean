import FlowTypedSpeciesLoop

/-! Complete filter callbacks before any result constructor can run.
The stage accepts exactly the post-loop destination and its physical
per-event byte reads. -/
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
variable {a : TypedSpecies.Input} {k : Element} {f : Factory} {le : Bool}
  {mem : Objects.DataViews.Bytes} {h t : Memory}
open Objects.ArrayCallback (Trail)
open TypedCallback (Log Call)
variable {u z : Loop}
open ByteConversions (Column)
variable {d : Values.Datum} {ys : Column}

def selected (a : TypedSpecies.Input) (d : Values.Datum) (out : Trail Log) : Code Column :=
  fetch (TypedCallback.destination a.base (constant .filter d) out) fun dest =>
    match dest with
    | .after xs => .done xs
    | _ => .blocked "missing filter output"

theorem selected_iff {out : Trail Log} :
    Flow.Runs machine (selected a d out) h ys t ↔
    TypedCallback.destination a.base (constant .filter d) out = some (.after ys) ∧ h = t := by
  rw [selected]
  cases result : TypedCallback.destination a.base (constant .filter d) out with
  | none => exact ⟨fun ran => (by cases ran),fun bad => (by cases bad.1)⟩
  | some dest =>
    cases dest with
    | none | before => exact ⟨fun ran => (by cases ran),fun bad => (by cases bad.1)⟩
    | after xs =>
      rw [fetch,Flow.Runs.done_iff]
      exact ⟨fun ⟨same,post⟩ => ⟨same ▸ rfl,post⟩,fun ⟨same,post⟩ => by cases same; exact ⟨rfl,post⟩⟩

def filter (a : TypedSpecies.Input) (k : Element) (f : Factory) (le : Bool)
    (mem : Objects.DataViews.Bytes) (d : Values.Datum) : Task Column :=
  (loop a k f le mem (constant .filter d)).bind fun out => direct (selected a d out)

theorem filter_iff (ready : Prepared a.sample k f le mem) :
    Flow.Runs vm (filter a k f le mem d) (h,u) ys (t,z) ↔
    Filtered a d k f le mem ys ∧ h = t ∧ u = z := by
  rw [filter,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨out,⟨_,_⟩,walk,write⟩
    obtain ⟨steps,rfl,rfl⟩ := (loop_iff ready).mp walk
    obtain ⟨last,rfl⟩ := direct_iff.mp write
    obtain ⟨recorded,rfl⟩ := selected_iff.mp last
    exact ⟨⟨out,steps,recorded,fun _ seen =>
      TypedCallback.physical (p := a.base) ready steps seen⟩,rfl,rfl⟩
  · rintro ⟨⟨out,steps,recorded,_⟩,rfl,rfl⟩
    exact ⟨out,(h,u),(loop_iff ready).mpr ⟨steps,rfl,rfl⟩,
      direct_iff.mpr ⟨selected_iff.mpr ⟨recorded,rfl⟩,rfl⟩⟩

end JsProof.Test262.TypedSpeciesComposition

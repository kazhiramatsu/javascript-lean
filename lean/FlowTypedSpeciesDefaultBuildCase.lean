import FlowTypedSpeciesDefaultMap
import FlowTypedSpeciesReturn
import FlowTypedSpeciesStart

/-! An ordinary assignment or getter can change the constructor
lookup. Construction, length validation and the normalized exit
precede any callback on the map path. -/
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
variable {args : Arguments}

def create (src : Witness) (args : Arguments) : TypedSpeciesComposition.Task Unit :=
  let r := native src args
  direct <| (allocate 2 args r id src).bind fun result =>
    require (result = .normal r) (.done ())

def Created (src : Witness) (args : Arguments) (h t : Memory) :=
  Produced (returned 2 args (native src args) id)
    src args h (.normal (native src args),t)

theorem create_iff :
    Flow.Runs vm (create w args) (h,u) () (t,z) ↔ Created w args h t ∧ u = z := by
  rw [create]
  dsimp only
  rw [direct_iff,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨answer,s,ran,last⟩,same⟩
    obtain ⟨rfl,done⟩ := Flow.Linear.require_iff.mp last
    cases done
    exact ⟨allocate_iff.mp ran,same⟩
  · rintro ⟨made,same⟩
    exact ⟨⟨_,_,allocate_iff.mpr made,Flow.Linear.require_iff.mpr ⟨rfl,.done⟩⟩,same⟩

theorem create_then {next : TypedSpeciesComposition.Task Unit} :
    Flow.Runs vm ((create w args).bind fun _ => next) (h,u) () (t,z) ↔
    ∃ s, Created w args h s ∧ Flow.Runs vm next (s,u) () (t,z) := by
  rw [Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,⟨s,v⟩,ran,last⟩
    obtain ⟨made,rfl⟩ := create_iff.mp ran
    exact ⟨s,made,last⟩
  · rintro ⟨s,made,last⟩
    exact ⟨(),(s,u),create_iff.mpr ⟨made,rfl⟩,last⟩

theorem filter_unique {ys : Column} (ready : Prepared a.sample k f le mem)
    (x : TypedSpecies.Filtered a d k f le mem xs) (y : TypedSpecies.Filtered a d k f le mem ys) :
    xs = ys := by
  have left := (filter_iff (h := initial) (u := idle) ready).mpr ⟨x,rfl,rfl⟩
  have right := (filter_iff (h := initial) (u := idle) ready).mpr ⟨y,rfl,rfl⟩
  exact (left.deterministic right).1

theorem mapped_length (done : Mapped a d k f le mem xs) : xs.length = a.cells.length := by
  obtain ⟨_,_,_,_,equal,_⟩ := done
  exact equal

def mappedWrites (a : TypedSpecies.Input) (k : Element) (f : Factory) (le : Bool)
    (mem : Bytes) (d : Values.Datum) : TypedSpeciesComposition.Task Unit :=
  (map a k f le mem d).bind fun values => put (fresh k values.length) le values

theorem mappedWrites_iff (ready : Prepared a.sample k f le mem) :
    Flow.Runs vm (mappedWrites a k f le mem d) (h,u) () (t,z) ↔
      Initialized a k f le mem (.map d) (fresh k a.cells.length) ∧ h = t ∧ u = z := by
  rw [mappedWrites,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨values,⟨_,_⟩,run,last⟩
    obtain ⟨mapped,rfl,rfl⟩ := (map_iff ready).mp run
    obtain ⟨⟨_,writes⟩,eq,same⟩ := put_iff.mp last
    have len := mapped_length mapped
    have init := Initialized.map mapped len writes
    rw [len] at init
    exact ⟨init,eq,same⟩
  · rintro ⟨init,rfl,rfl⟩
    generalize result : fresh k a.cells.length = dst at init
    cases init with
    | map mapped _ writes =>
      exact ⟨_,(h,u),(map_iff ready).mpr ⟨mapped,rfl,rfl⟩,put_iff.mpr ⟨⟨_,writes⟩,rfl,rfl⟩⟩

end JsProof.Test262.TypedSpeciesDefaultComposition

import FlowTypedSpeciesDefaultBuildCase
import FlowLinearChange

/-! Pass the actual kept list from the filter walk across constructor
selection. Map begins its walk on the other side of construction.
Slice copies the source byte window and subarray shares the original. -/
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

def copiedView (mem : Bytes) (size : Nat) : TypedSpeciesComposition.Task Unit :=
  direct <| (Flow.Linear.isolate mem
    (Flow.Linear.modify fun source => clone source size)).bind fun _ => .done ()

theorem copy_iff {size : Nat} :
    Flow.Runs vm (copiedView mem size) (h,u) () (t,z) ↔ h = t ∧ u = z := by
  rw [copiedView,direct_iff,Flow.Linear.runs_iff,Flow.Linear.sequence,Flow.Linear.isolate_eq]
  exact ⟨fun ⟨eq,same⟩ => ⟨(Prod.mk.inj (Option.some.inj
      (show some ((),h) = some ((),t) from eq))).2,same⟩,
    fun ⟨eq,same⟩ => ⟨eq ▸ rfl,same⟩⟩

def method (a : TypedSpecies.Input) (k : Element) (f : Factory) (le : Bool)
    (mem : Bytes) : TypedSpecies.Op → TypedSpeciesComposition.Task Unit
  | .filter d =>
    (TypedSpeciesComposition.filter a k f le mem d).bind fun kept =>
      (create (original a k f) (.size kept.length)).bind fun _ =>
        put (fresh k kept.length) le kept
  | .map d =>
    (create (original a k f) (.size a.cells.length)).bind fun _ => mappedWrites a k f le mem d
  | .slice =>
    (create (original a k f) (.size a.cells.length)).bind fun _ =>
      copiedView mem (a.cells.length * k.bytes)
  | .subarray => create (original a k f)
      (.region TypedSpecies.sourceBuffer 0 (original a k f).view.fixed)

theorem method_iff (ready : Prepared a.sample k f le mem) :
    Flow.Runs vm (method a k f le mem op) (h,u) () (t,z) ↔
    Completed a k f le mem op h t ∧ u = z := by
  constructor
  · intro run
    cases op with
    | filter d =>
      rw [method,Flow.Runs.bind_iff] at run
      obtain ⟨kept,⟨_,_⟩,walk,rest⟩ := run
      obtain ⟨filtered,rfl,rfl⟩ := (filter_iff ready).mp walk
      obtain ⟨s,constructed,finish⟩ := create_then.mp rest
      obtain ⟨⟨_,writes⟩,rfl,same⟩ := put_iff.mp finish
      exact ⟨⟨TypedSpecies.lookup _ _,_,.filter filtered,.size,constructed,.filter filtered writes⟩,same⟩
    | map d =>
      obtain ⟨s,constructed,finish⟩ := create_then.mp run
      obtain ⟨init,rfl,same⟩ := (mappedWrites_iff ready).mp finish
      exact ⟨⟨TypedSpecies.lookup _ _,_,.map,.size,constructed,init⟩,same⟩
    | slice =>
      obtain ⟨s,constructed,finish⟩ := create_then.mp run
      obtain ⟨rfl,same⟩ := copy_iff.mp finish
      exact ⟨⟨TypedSpecies.lookup _ _,_,.slice,.size,constructed,.slice (copied _ _).1 (copied _ _).2⟩,same⟩
    | subarray => exact ⟨⟨TypedSpecies.lookup _ _,_,.subarray,.share rfl,
        (create_iff.mp run).1,.subarray⟩,(create_iff.mp run).2⟩
  · rintro ⟨⟨_,args,began,_,constructed,init⟩,rfl⟩
    cases began with
    | filter kept =>
      generalize dst : native _ _ = target at init
      cases init with
      | filter output writes =>
        cases filter_unique ready kept output
        exact Flow.Runs.bind_iff.mpr ⟨_,(h,u),(filter_iff ready).mpr ⟨kept,rfl,rfl⟩,
          create_then.mpr ⟨_,constructed,put_iff.mpr ⟨⟨_,writes⟩,rfl,rfl⟩⟩⟩
    | map =>
      exact create_then.mpr ⟨_,constructed,(mappedWrites_iff ready).mpr ⟨init,rfl,rfl⟩⟩
    | slice => exact create_then.mpr ⟨_,constructed,copy_iff.mpr ⟨rfl,rfl⟩⟩
    | subarray => exact create_iff.mpr ⟨constructed,rfl⟩

end JsProof.Test262.TypedSpeciesDefaultComposition

import FlowTypedSpeciesFilter

/-! Filter derives the output length from the kept prefix, map and
slice use the input length, and subarray carries the optional fixed
view length as a distinct operand. -/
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
variable {op : TypedSpecies.Op} {args : Arguments}

def start (a : TypedSpecies.Input) (k : Element) (f : Factory) (le : Bool)
    (mem : Objects.DataViews.Bytes) : TypedSpecies.Op → Task Arguments
  | .filter d => (filter a k f le mem d).bind fun xs => .done (.size xs.length)
  | .map _ | .slice => .done (.size a.cells.length)
  | .subarray => .done (.region sourceBuffer 0 (original a k f).view.fixed)

theorem start_iff (ready : Prepared a.sample k f le mem) :
    Flow.Runs vm (start a k f le mem op) (h,u) args (t,z) ↔
    Began a k f le mem op args ∧ h = t ∧ u = z := by
  constructor
  · intro run
    cases op with
    | filter d =>
      rw [start,Flow.Runs.bind_iff] at run
      obtain ⟨xs,⟨_,_⟩,ran,done⟩ := run
      cases done
      obtain ⟨kept,rfl,rfl⟩ := (filter_iff ready).mp ran
      exact ⟨.filter kept,rfl,rfl⟩
    | map => cases run; exact ⟨.map,rfl,rfl⟩
    | slice => cases run; exact ⟨.slice,rfl,rfl⟩
    | subarray => cases run; exact ⟨.subarray,rfl,rfl⟩
  · rintro ⟨began,rfl,rfl⟩
    cases began with
    | filter kept =>
      exact Flow.Runs.bind_iff.mpr ⟨_,_,(filter_iff ready).mpr ⟨kept,rfl,rfl⟩,.done⟩
    | map | slice | subarray => exact .done

theorem start_then {A : Type} {next : Arguments → Task A} {v : A}
    (ready : Prepared a.sample k f le mem) :
    Flow.Runs vm ((start a k f le mem op).bind next) (h,u) v (t,z) ↔
    ∃ args, Began a k f le mem op args ∧ Flow.Runs vm (next args) (h,u) v (t,z) := by
  rw [Flow.Runs.bind_iff]
  constructor
  · rintro ⟨args,⟨_,_⟩,first,rest⟩
    obtain ⟨began,rfl,rfl⟩ := (start_iff ready).mp first
    exact ⟨_,began,rest⟩
  · rintro ⟨args,began,rest⟩
    exact ⟨args,_,(start_iff ready).mpr ⟨began,rfl,rfl⟩,rest⟩

end JsProof.Test262.TypedSpeciesComposition

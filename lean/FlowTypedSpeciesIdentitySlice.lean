import FlowTypedSpeciesIdentityAction
import FlowTypedSpeciesCountRun

/-! The postcondition of the bulk transfer fixes every byte, including
the unused suffix of the destination and all non-destination buffers.
Use pointwise agreement to run the read-back on the canonical image. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedSpeciesIdentityComposition
open TypedSpeciesIdentity
open Objects.TypedArrays (Element Witness)
open Objects.DataViews (Bytes)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open Flow.Linear (machine expansion effect require)
variable {w : Witness} {le : Bool} {s t : Bytes} {xs ys : Column}
open TypedSpeciesDefault (fresh)
open TypedSpeciesCount (blank)
open TypedFill (fill filled canonical transport Same)
variable {d : Destination} {k : Element} {mem post : Bytes}
open Objects.TypedArrays.Species (Arguments)
open TypedSpecies (Memory original resultId customId)
open TypedSpeciesRegionArgs (receiverId stored)
open TypedSpeciesComposition (Code allocate allocate_iff Loop idle)
open TypedSpeciesCountComposition (vm Action direct direct_iff)
open TypedArrayFamily (Factory)
variable {a : TypedSpecies.Input} {f : Factory} {args : Arguments} {extra : Bool}
  {h b : Memory} {u z : Loop}
open TypedSpeciesCountComposition (gather gather_iff)
open TypedSpeciesCount (Body map_length)
open TypedArrayIndex (Prepared)
variable {fn : Body} {isMap : Bool} {task : TypedSpeciesIdentity.Task}
open TypedSpeciesCount (copyWindow Copied)
open TypedSpeciesCountComposition (blit blit_iff)
open TypedSpeciesRegionArgs (sliced selected region forwarded)
open TypedArraySetup (tracks)
variable {n : Nat}

theorem image {start count : Nat} (moved : Copied mem k start count post) :
    Same (copyWindow mem (start*k.bytes) (count*k.bytes)) post := by
  intro j i
  by_cases hit : j = TypedSpecies.outputBuffer
  · subst j
    rw [copyWindow,ite_eq_left rfl]
    by_cases inside : i < count*k.bytes
    · rw [ite_eq_left inside]; exact (moved.copied i inside).symm
    · rw [ite_eq_right inside]; exact (moved.zeroes i (Nat.le_of_not_lt inside)).symm
  · rw [copyWindow,ite_eq_right hit]
    exact (moved.source j hit i).symm

def slice (a : TypedSpecies.Input) (k : Element) (f : Factory) (le : Bool)
    (mem : Bytes) (n : Nat) (ys : Column) : Action Unit :=
  let xs := a.cells.drop 1
  let dst := fresh k xs.length
  (construct a k f (.counted n) (.size xs.length) dst false).bind fun _ =>
    direct <| (Flow.Linear.isolate mem <|
      (blit k 1 xs.length).bind fun _ => inspect dst le ys).bind fun _ =>
        require (xs = ys) (.done ())

theorem slice_iff :
    (∃ last, Call (slice a k f le mem n ys) last) ↔
    Executed a k f le mem (.window (.counted n) false) ys := by
  constructor
  · rintro ⟨last,trace⟩
    obtain ⟨⟨⟩,⟨_,_⟩,made,next⟩ := Flow.Runs.bind_iff.mp (Flow.VM.execution_iff.mp trace)
    obtain ⟨returned,_,_⟩ := construct_iff.mp made
    obtain ⟨⟨⟨⟩,post⟩,_,copy,checked⟩ := Flow.Runs.bind_iff.mp (direct_iff.mp next).1
    obtain ⟨rfl,_⟩ := Flow.Linear.require_iff.mp checked
    obtain ⟨⟨⟩,_,transfer,read⟩ := Flow.Runs.bind_iff.mp (Flow.Linear.isolate_iff.mp copy).1
    exact .slice rfl returned (blit_iff.mp transfer).2 (inspect_iff.mp read).1
  · intro done
    cases done with
    | slice eq made moved visible =>
      subst ys
      have ok := observed (image moved) visible
      exact ⟨_,Flow.VM.execution_iff.mpr (Flow.Runs.bind_iff.mpr
        ⟨(),(_,idle),construct_iff.mpr ⟨made,rfl,rfl⟩,direct_iff.mpr
          ⟨Flow.Runs.bind_iff.mpr ⟨((),_),_,Flow.Linear.isolate_iff.mpr
            ⟨Flow.Runs.bind_iff.mpr ⟨(),_,blit_iff.mpr ⟨rfl,TypedSpeciesCount.copied ..⟩,
              inspect_iff.mpr ⟨ok,rfl⟩⟩,rfl⟩,Flow.Linear.require_iff.mpr ⟨rfl,.done⟩⟩,rfl⟩⟩)⟩

end JsProof.Test262.TypedSpeciesIdentityComposition

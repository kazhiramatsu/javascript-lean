import FlowTypedSpeciesIdentityAction

/-! Read the same buffer through a one-element offset, using each of
the actual argument lists considered by the reference. Indexed values
remain observable with either call convention. -/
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
open TypedSpeciesRegionArgs (sliced selected region forwarded)
open TypedArraySetup (tracks)
variable {n : Nat}

def view (a : TypedSpecies.Input) (k : Element) (f : Factory) (le : Bool)
    (mem : Bytes) (n : Nat) (ys : Column) (extra : Bool) : Action Unit :=
  let dst := sliced k (tracks f) ys.length
  (construct a k f (.counted n) (region (original a k f) a.cells.length) dst extra).bind fun _ =>
    direct <| (Flow.Linear.isolate (aliased mem) (inspect dst le ys)).bind fun _ => .done ()

def Shared (a : TypedSpecies.Input) (k : Element) (f : Factory) (le : Bool)
    (mem : Bytes) (n : Nat) (ys : Column) :=
  TypedSpeciesRegionArgs.Requested a k f ys.length ∧
    ∀ extra, ∃ last, Call (view a k f le mem n ys extra) last

theorem view_iff (request : TypedSpeciesRegionArgs.Requested a k f ys.length) :
    (∃ last, Call (view a k f le mem n ys extra) last) ↔
    Returned a k f (.counted n) (selected k (tracks f) ys.length)
      (sliced k (tracks f) ys.length) extra ∧
    Observed (sliced k (tracks f) ys.length) le (aliased mem) ys := by
  rw [view,request.computed]
  constructor
  · rintro ⟨_,trace⟩
    obtain ⟨⟨⟩,⟨_,_⟩,made,next⟩ := Flow.Runs.bind_iff.mp (Flow.VM.execution_iff.mp trace)
    obtain ⟨⟨⟨⟩,_⟩,_,read,_⟩ := Flow.Runs.bind_iff.mp (direct_iff.mp next).1
    exact ⟨(construct_iff.mp made).1,(inspect_iff.mp (Flow.Linear.isolate_iff.mp read).1).1⟩
  · rintro ⟨made,visible⟩
    exact ⟨_,Flow.VM.execution_iff.mpr (Flow.Runs.bind_iff.mpr
      ⟨(),(_,idle),construct_iff.mpr ⟨made,rfl,rfl⟩,direct_iff.mpr
        ⟨Flow.Runs.bind_iff.mpr ⟨((),_),_,Flow.Linear.isolate_iff.mpr
          ⟨inspect_iff.mpr ⟨visible,rfl⟩,rfl⟩,.done⟩,rfl⟩⟩)⟩

theorem shared_iff :
    Shared a k f le mem n ys ↔ Executed a k f le mem (.window (.counted n) true) ys := by
  constructor
  · rintro ⟨request,runs⟩
    exact .subarray ⟨request,fun padded => ⟨forwarded ..,((view_iff request).mp (runs padded)).1⟩,
      ((view_iff request).mp (runs false)).2⟩
  · intro done
    cases done with
    | subarray ok =>
      exact ⟨ok.request,fun pad => (view_iff ok.request).mpr ⟨(ok.forwarded pad).2,ok.contents⟩⟩

end JsProof.Test262.TypedSpeciesIdentityComposition

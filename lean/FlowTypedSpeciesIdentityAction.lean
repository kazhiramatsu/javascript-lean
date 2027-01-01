import FlowTypedSpeciesIdentityCreate
import Test262TypedSpeciesIdentity

/-! The callback and constructor share one chronological execution.
Filter computes its argument after obtaining the selected column. Map
uses the input length before running the callback. -/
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

def write (a : TypedSpecies.Input) (k : Element) (f : Factory) (le : Bool)
    (mem : Bytes) (d : Destination) (byCallback : Bool) (args : Arguments)
    (xs ys : Column) : Action Unit :=
  let target := d.kind a.family k byCallback
  (construct a k f d args (fresh target (d.length xs.length)) false).bind fun _ =>
    contents target le mem d xs ys

theorem write_iff {byCallback : Bool} :
    Flow.Runs vm (write a k f le mem d byCallback args xs ys) (stored,u) () (b,z) ↔
    Written a k f le mem d byCallback args xs ys ∧ b = d.call args false stored ∧ u = z := by
  rw [write]
  dsimp only
  rw [Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,⟨_,_⟩,call,more⟩
    obtain ⟨returned,rfl,rfl⟩ := construct_iff.mp call
    obtain ⟨values,eq,same⟩ := contents_iff.mp more
    exact ⟨⟨returned,values⟩,eq.symm,same⟩
  · rintro ⟨⟨returned,values⟩,rfl,rfl⟩
    exact ⟨(),(_,u),construct_iff.mpr ⟨returned,rfl,rfl⟩,
      contents_iff.mpr ⟨values,rfl,rfl⟩⟩

def invoke (a : TypedSpecies.Input) (k : Element) (f : Factory) (le : Bool)
    (mem : Bytes) (d : Destination) (isMap : Bool) (fn : Body) (ys : Column) : Action Unit :=
  if isMap then
    let target := d.kind a.family k true
    (construct a k f d (.size a.cells.length)
      (fresh target (d.length a.cells.length)) false).bind fun _ =>
      (gather a k f le mem .map fn).bind fun xs => contents target le mem d xs ys
  else
    (gather a k f le mem .filter fn).bind fun xs =>
      write a k f le mem d true (.size xs.length) xs ys

def Call (action : Action Unit) (last : Memory) :=
  Flow.VM.Trace vm.expand (Flow.VM.start action (stored,idle)) (Flow.VM.start (.done ()) (last,idle))

theorem invoke_iff (ready : Prepared a.sample k f le mem) :
    (∃ last, Call (invoke a k f le mem d isMap fn ys) last) ↔
    Executed a k f le mem (.callback d isMap fn) ys := by
  constructor
  · rintro ⟨last,run⟩
    rw [Call,Flow.VM.execution_iff,invoke] at run
    cases isMap with
    | true =>
      obtain ⟨⟨⟩,⟨_,_⟩,made,rest⟩ := Flow.Runs.bind_iff.mp run
      obtain ⟨returned,_,_⟩ := construct_iff.mp made
      obtain ⟨xs,⟨_,_⟩,steps,done⟩ := Flow.Runs.bind_iff.mp rest
      have image := ((gather_iff ready).mp steps).1
      refine .map returned image ⟨?_,(contents_iff.mp done).1⟩
      rw [map_length image]
      exact returned
    | false =>
      obtain ⟨xs,⟨_,_⟩,steps,last⟩ := Flow.Runs.bind_iff.mp run
      obtain ⟨image,rfl,rfl⟩ := (gather_iff ready).mp steps
      exact .filter image (write_iff.mp last).1
  · intro done
    cases done with
    | map made steps written =>
      exact ⟨_,Flow.VM.execution_iff.mpr (Flow.Runs.bind_iff.mpr
        ⟨(),(_,idle),construct_iff.mpr ⟨made,rfl,rfl⟩,Flow.Runs.bind_iff.mpr
          ⟨_,(_,idle),(gather_iff ready).mpr ⟨steps,rfl,rfl⟩,
            contents_iff.mpr ⟨written.2,rfl,rfl⟩⟩⟩)⟩
    | filter steps written =>
      exact ⟨_,Flow.VM.execution_iff.mpr (Flow.Runs.bind_iff.mpr
        ⟨_,(stored,idle),(gather_iff ready).mpr ⟨steps,rfl,rfl⟩,
          write_iff.mpr ⟨written,rfl,rfl⟩⟩)⟩

end JsProof.Test262.TypedSpeciesIdentityComposition

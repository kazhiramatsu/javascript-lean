import FlowTypedSpeciesResizeTrace
import FlowTypedCallbackInit
import Test262TypedSpeciesDestinationViews

/-! Two independent buffers. The destination is shrunk before the
literal and its receiver binding are installed on the constructor heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedSpeciesDestinationComposition
open TypedSpecies (Memory Began Failure original initial)
open TypedSpecies (customId resultId projected ops selection sourceBuffer outputBuffer)
open TypedSpeciesResize (stored invoked)
open Objects.TypedArrays (validate)
open Objects.DataViews (Bytes)
open Objects.SpeciesConstructor (Selected)
open TypedSpeciesDestination
open TypedSpeciesComposition (Code edit edit_iff)
open Objects.DataViews (zeros)
open Objects.Resizable (Block Resize)
open TypedSpecies (symbol)
variable {p : TypedSpeciesDestination.Program}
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
variable {op : TypedSpecies.Op} {n : Nat}
open TypedSpeciesResizeComposition (Combined left step shrink_iff)

def install : Code Unit :=
  fetch (Objects.Properties.define {} symbol descriptor) fun obj =>
    .read fun s => .write (s.setNode 3 obj) (edit (.write .own (.object 3)))

theorem install_iff :
    Flow.Runs machine install initial () stored ↔
      Objects.Properties.Applied {} symbol descriptor holder ∧
        TypedSpecies.Changed (initial.setNode 3 holder) (.write .own (.object 3)) stored := by
  have made := literal_installed.1
  rw [install,Objects.Properties.define_iff.mpr made,fetch,Flow.Runs.read_iff,Flow.Runs.write_iff,
    edit_iff]
  exact ⟨fun hit => ⟨made,hit⟩,And.right⟩

def setup : Flow.Linear.Code Combined Unit :=
  (step .shrink).bind fun _ => left.lift id install

theorem setup_iff {b c : Block} :
    Flow.VM.Trace expansion (Flow.VM.start setup (initial,b))
      (Flow.VM.start (.done ()) (stored,c)) ↔
    Resize outputBuffer b 0 true (true,c) ∧
    Objects.Properties.Applied {} symbol descriptor holder ∧
      TypedSpecies.Changed (initial.setNode 3 holder) (.write .own (.object 3)) stored := by
  rw [Flow.VM.execution_iff,setup,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,⟨s,m⟩,first,last⟩
    obtain ⟨shrunk,eq⟩ := shrink_iff.mp first
    subst s
    obtain ⟨done,keep⟩ := (Flow.Linear.lift_iff left).mp last
    have same : m = c := congrArg Prod.snd keep
    subst m
    exact ⟨shrunk,install_iff.mp done⟩
  · rintro ⟨shrunk,ok⟩
    exact ⟨(),(initial,c),shrink_iff.mpr ⟨shrunk,rfl⟩,
      (Flow.Linear.lift_iff left).mpr ⟨install_iff.mpr ok,rfl⟩⟩

structure Ready (p : TypedSpeciesDestination.Program) (k : Element) (le : Bool) : Prop where
  limit : p.size ≤ p.limit
  source : Objects.Resizable.create 0 (sourceView k) p.block =
    some (original (p.source k) k .resizable)
  length : (original (p.source k) k .resizable).length = some (p.count k)
  filled : TypedFill.Initialized (p.source k).sample k .resizable le zeros
  resultLimit : p.output ≤ p.maximum
  returned : let destination := (p.destination k).block zeros
    Objects.Resizable.create resultId (TypedSpeciesResize.start k) destination =
      some (Objects.Resizable.sample resultId (TypedSpeciesResize.start k) destination)
  order : let destination := (p.destination k).block zeros
    ∃ b, Flow.VM.Trace expansion (Flow.VM.start setup (initial,destination))
      (Flow.VM.start (.done ()) (stored,b)) ∧
      (∀ i, b.data sourceBuffer i = p.block.data sourceBuffer i) ∧
      Objects.Resizable.sample resultId (TypedSpeciesResize.start k) b = projected k none

theorem ready_iff : Ready p k le ↔ Live p k le := by
  constructor
  · rintro ⟨ok,src,len,fill,size,created,b,ran,preserved,detected⟩
    obtain ⟨shrunk,rest⟩ := setup_iff.mp ran
    exact ⟨ok,src,len,TypedFill.initialized_iff.mp fill,size,created,b,shrunk,preserved,detected,rest⟩
  · rintro ⟨ok,src,len,fill,size,created,b,shrunk,preserved,detected,rest⟩
    exact ⟨ok,src,len,TypedFill.initialized_iff.mpr fill,size,created,b,
      setup_iff.mpr ⟨shrunk,rest⟩,preserved,detected⟩

end JsProof.Test262.TypedSpeciesDestinationComposition

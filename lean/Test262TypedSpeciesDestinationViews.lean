import Test262TypedSpeciesDestinationRead

/-!
Relate the exposed zero-filled source block to the typed callback
machine and track the distinct block before and after shrinking.
The resizable constructor tag here describes the view layout, not an
extra harness visit. The private holder has an own species data property.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSpeciesDestination
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (targetId callbackId firstId secondId target)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take word text datum Reader Atom)
open Assignments (ascii)
open TypedCallback (Call Check Query)
open TypedCallback.Read (family named finish raises simple same method checks logInit
  expected binding index logTest ret close)

open TypedArrays.Species (Arguments Produced)
open TypedArrayStates (Layout)
open TypedArrayFamily (Family)
open TypedCallback (Parts compatible)
open TypedCallback.Read (nat create)
open SpeciesConstructor (ctorKey Selected)
open TypedArrays (Witness)
open TypedSpecies (Input Memory Edit Site Failure Changed Began Complete request kept
  sourceBuffer outputBuffer resultId original selection initial)
open TypedSpecies.Read (ctor box species define input literal endAll endPass)
open TypedArrays.Species (Sufficient)
open TypedSpecies (customId symbol)
open TypedArraySetup (tracks)
open TypedArrays.Species (number)
open TypedSpecies (Op projected ops returned)
open Resizable (Block Resize)
open TypedArrays (View)
open TypedArrayIndex (Filled converted)
open TypedArrayResize (format codec zeroValue)
open DataViews (Bytes zeros)
open TypedSpeciesResize (stored invoked)
open TypedSpeciesResize.Read (direct)

def descriptor : Objects.Properties.Fields :=
  {enumerable:=some true,configurable:=some true,writable:=some true,value:=some (.object customId)}

def holder : Object := {properties:=[(symbol,.fresh (.object customId))]}

theorem literal_installed :
    Objects.Properties.Applied {} symbol descriptor holder ∧
    Changed (initial.setNode 3 holder) (.write .own (.object 3)) stored :=
  ⟨Objects.Properties.define_iff.mp rfl,TypedSpecies.changed rfl⟩

set_option exponentiation.threshold 4096 in
theorem zero_value (k : Element) :
    converted k (zero k) = zeroValue k ∧ zeroValue k = .primitive (zero k) := by
  cases k <;> exact ⟨rfl,rfl⟩

theorem zero_filled (w : Witness) (le : Bool) (i count : Nat) :
    Filled w le i (List.replicate count (zero w.view.element)) zeros zeros := by
  induction count generalizing i with
  | zero => exact .nil
  | succ n ih =>
    rw [List.replicate_succ]
    refine .cons (word:=0) (nan:=false) ?_ ?_ ?_ (ih _)
    · rw [(zero_value _).1]
      exact (codec _).2.2
    · exact (codec _).2.1.trans (zero_value _).2
    · constructor
      · intro j _
        rw [DataViews.octet,Nat.zero_div]
        rfl
      · intro _ _ _
        rfl

variable {p : Program} {k : Element} {le : Bool}

def Program.block (p : Program) : Block := ⟨p.size,p.limit,zeros⟩

def sourceView (k : Element) : TypedArrays.View := ⟨k,sourceBuffer,0,none⟩

theorem zeroed (ok : (p.source k).valid = true) (member : k ∈ p.family.elements true)
    (le : Bool) : Prepared (p.source k).sample k .resizable le zeros := by
  have good := (Bool.and_eq_true_iff.mp ok).1
  have each := (Bool.and_eq_true_iff.mp good).2
  have checked := (Values.checked_all _ _).mp each k member
  have size := (Bool.and_eq_true_iff.mp checked).1
  have belongs : Factory.resizable ∈ TypedArraySetup.factories
      (p.source k).sample.request.selection ⟨false,true,false⟩ := by
    exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  refine ⟨TypedArraySetup.built size belongs,TypedArrayIndex.length size _,?_,
    fun _ => by contradiction,fun _ => by contradiction⟩
  exact zero_filled _ _ _ _

structure Live (p : Program) (k : Element) (le : Bool) : Prop where
  limit : p.size ≤ p.limit
  source : Resizable.create 0 (sourceView k) p.block =
    some (original (p.source k) k .resizable)
  length : (original (p.source k) k .resizable).length = some (p.count k)
  filled : Prepared (p.source k).sample k .resizable le zeros
  resultLimit : p.output ≤ p.maximum
  returned : let destination := (p.destination k).block zeros
    Resizable.create resultId (TypedSpeciesResize.start k) destination =
      some (Resizable.sample resultId (TypedSpeciesResize.start k) destination)
  order : let destination := (p.destination k).block zeros
    ∃ b, Resize outputBuffer destination 0 true (true,b) ∧
      (∀ i, b.data sourceBuffer i = p.block.data sourceBuffer i) ∧
      Resizable.sample resultId (TypedSpeciesResize.start k) b = projected k none ∧
      Objects.Properties.Applied {} symbol descriptor holder ∧
      Changed (initial.setNode 3 holder) (.write .own (.object 3)) stored

theorem live (bounds : p.size ≤ p.limit ∧ p.output ≤ p.maximum)
    (good : (p.source k).valid = true) (member : k ∈ p.family.elements true)
    (actual : p.count k * k.bytes = p.size) (le : Bool) : Live p k le := by
  have raw := Resizable.full 0 sourceBuffer k p.block
  have ready := zeroed good member le
  have output := TypedSpeciesResize.prepared (p:=p.destination k) bounds.2 k zeros
  have same : Resizable.sample 0 (sourceView k) p.block =
      original (p.source k) k .resizable := by
    change (Witness.mk 0 (sourceView k) (.live p.size)) =
      (Witness.mk 0 (sourceView k) (.live ((List.replicate (p.count k) (zero k)).length*k.bytes)))
    rw [List.length_replicate,actual]
  refine ⟨bounds.1,raw.1.trans (congrArg some same),?_,ready,bounds.2,output.installed,?_⟩
  · rw [← same]
    exact raw.2
  · exact ⟨_,.transferred (Nat.zero_le _),output.preserved,output.shrunk,literal_installed⟩
end JsProof.Test262.TypedSpeciesDestination

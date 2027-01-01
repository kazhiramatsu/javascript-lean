import FlowTypedCallbackInit
import Test262TypedSpeciesDefaultTransfer

/-! Result cells use numeric conversion and concrete byte order. Unlike
initializer cells, a converted result need not round-trip to its input.
A nonempty run determines the exact reference image point by point. -/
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
open Objects.DataViews (Bytes)
open TypedArrayResize (format)
open TypedArrayIndex (region converted)
open TypedSpeciesDefault (Writes)
open TypedFill (Same)
open ByteConversions (Column)
variable {s b c : Bytes} {w : Witness} {i : Nat} {xs : Column}

def transfer (w : Witness) (le : Bool) (i : Nat) : Column → Flow.Linear.Code Bytes Unit
  | [] => .done ()
  | x :: rest =>
    fetch ((format w.view.element).encode (converted w.view.element x)) fun word =>
      .read fun bytes =>
        .write ((region w le i).write word.1 bytes) (transfer w le (i+1) rest)

theorem transferred {x : Values.Datum} :
    Flow.Runs machine (transfer w le i (x :: xs)) s () b ↔
    ∃ word nan, (format w.view.element).encode (converted w.view.element x) = some (word,nan) ∧
      Flow.Runs machine (transfer w le (i+1) xs) ((region w le i).write word s) () b := by
  rw [transfer]
  cases (format w.view.element).encode (converted w.view.element x) with
  | none =>
    constructor
    · intro ran; cases ran
    · rintro ⟨_,_,bad,_⟩; cases bad
  | some pair =>
    obtain ⟨word,nan⟩ := pair
    rw [fetch,Flow.Runs.read_iff,Flow.Runs.write_iff]
    constructor
    · exact fun ok => ⟨_,_,rfl,ok⟩
    · rintro ⟨_,_,eq,ok⟩; cases eq; exact ok

theorem realizes (steps : Writes w le i xs b c) (before : Same s b) :
    ∃ result, Flow.Runs machine (transfer w le i xs) s () result ∧ Same result c := by
  induction steps generalizing s with
  | nil => exact ⟨s,.done,before⟩
  | cons encoded stored _ ih =>
    obtain ⟨result,more,post⟩ := ih (TypedFill.same_write before stored)
    exact ⟨result,transferred.mpr ⟨_,_,encoded,more⟩,post⟩

theorem matches_image (steps : Flow.Runs machine (transfer w le i xs) s () b) (image : Same b c)
    (empty : xs = [] → c = b) : Writes w le i xs s c := by
  induction xs generalizing i s with
  | nil => cases steps; rw [empty rfl]; exact .nil
  | cons x xs ih =>
    obtain ⟨word,_,encoded,rest⟩ := transferred.mp steps
    cases xs with
    | nil =>
      cases rest
      exact .cons encoded (TypedFill.stored_image ((region w le i).stores word s) image) .nil
    | cons =>
      exact .cons encoded ((region w le i).stores word s) (ih rest (fun no => by cases no))

def Written (w : Witness) (le : Bool) (i : Nat) (xs : Column) (s b : Bytes) :=
  ∃ result, Flow.VM.Trace expansion (Flow.VM.start (transfer w le i xs) s)
    (Flow.VM.start (.done ()) result) ∧ Same result b ∧ (xs = [] → b = result)

theorem written_iff : Written w le i xs s b ↔ Writes w le i xs s b := by
  constructor
  · rintro ⟨result,run,same,empty⟩
    exact matches_image (Flow.VM.execution_iff.mp run) same empty
  · intro steps
    obtain ⟨result,ran,same⟩ := realizes steps (TypedFill.identical s)
    refine ⟨result,Flow.VM.execution_iff.mpr ran,same,?_⟩
    intro nil
    subst xs
    cases steps
    cases ran
    rfl

end JsProof.Test262.TypedSpeciesComposition

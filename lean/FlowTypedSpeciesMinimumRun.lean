import FlowTypedSpeciesMinimumCheck

/-! A single VM executes the pre-construction callback, tests the
requested length, invokes both getters and the constructor, validates
its result, and delivers the exception with the retained heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedSpeciesMinimum
open TypedSpecies (Memory Began Failure original initial)
open TypedSpecies (customId resultId projected ops selection sourceBuffer outputBuffer)
open TypedSpeciesResize (stored invoked)
open Objects.TypedArrays (validate)
open Objects.DataViews (Bytes)
open Objects.SpeciesConstructor (Selected)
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
variable {op : TypedSpecies.Op} {n : Nat}

def execute (a : TypedSpecies.Input) (k : Element) (f : Factory) (le : Bool)
    (mem : Bytes) (op : TypedSpecies.Op) (n : Nat) :
    TypedSpeciesComposition.Task (Objects.Completion Witness) :=
  (TypedSpeciesComposition.start a k f le mem op).bind fun args =>
    direct <| require (args = .size n) (produce (original a k f) args)

def Failed (a : TypedSpecies.Input) (k : Element) (f : Factory) (le : Bool)
    (mem : Bytes) (op : TypedSpecies.Op) (n : Nat) :=
  Flow.VM.Trace expand (Flow.VM.start (execute a k f le mem op n) (stored,idle))
    (Flow.VM.start (.done .typeError) (invoked,idle))

theorem failed_iff (ready : Prepared a.sample k f le mem) :
    Failed a k f le mem op n ↔
    Began a k f le mem op (.size n) ∧ 0 < n := by
  rw [Failed,Flow.VM.execution_iff,execute,start_then ready]
  constructor
  · rintro ⟨args,began,run⟩
    obtain ⟨eq,made⟩ := Flow.Linear.require_iff.mp (direct_iff.mp run).1
    subst args
    exact ⟨began,insufficient_iff.mp (produce_iff.mp made)⟩
  · rintro ⟨began,yes⟩
    exact ⟨_,began,direct_iff.mpr
      ⟨Flow.Linear.require_iff.mpr ⟨rfl,produce_iff.mpr (insufficient_iff.mpr yes)⟩,rfl⟩⟩

end JsProof.Test262.TypedSpeciesMinimum

import FlowTypedSpeciesStart
import FlowTypedSpeciesSeries
import FlowTypedSpeciesEdit
import Test262TypedSpeciesGate

/-! Execute the actual species path. The expected failure must be
delivered before any map callback, and the continuing script sees the
heap returned by the failing getter or constructor. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedSpeciesGateComposition
open TypedSpecies (Memory Began Failure original initial)
open TypedSpeciesGate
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
variable {args : Arguments} {expected : Failure} {n : Option Nat}

def countOK (size : Nat) (out : Objects.Completion Witness) (expected : Option Nat) :=
  match expected with
  | none => true
  | some count => decide ((mapVisits size out).length = count)

def expect (a : TypedSpecies.Input) (k : Element) (f : Factory) (args : Arguments)
    (expected : Failure) (n : Option Nat) : Code Unit :=
  (produce (original a k f) args).bind fun result =>
    require (result = expected.completion) <|
      require (countOK a.cells.length result n = true) (.done ())

theorem expect_iff :
    Flow.Runs machine (expect a k f args expected n) h () t ↔
      Produced (TypedSpecies.ops k) (original a k f) args h (expected.completion,t) ∧
      countOK a.cells.length expected.completion n = true := by
  rw [expect,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨result,s,ran,more⟩
    obtain ⟨rfl,checked⟩ := Flow.Linear.require_iff.mp more
    obtain ⟨count,done⟩ := Flow.Linear.require_iff.mp checked
    cases done
    exact ⟨produce_iff.mp ran,count⟩
  · rintro ⟨hit,count⟩
    exact ⟨_,_,produce_iff.mpr hit,Flow.Linear.require_iff.mpr
      ⟨rfl,Flow.Linear.require_iff.mpr ⟨count,.done⟩⟩⟩

def command (a : TypedSpecies.Input) (k : Element) (f : Factory) (le : Bool)
    (mem : Objects.DataViews.Bytes) : Cmd → TypedSpeciesComposition.Task Unit
  | .change e => direct (edit e)
  | .invoke op bad => (TypedSpeciesComposition.start a k f le mem op).bind fun args => direct (expect a k f args bad none)
  | .countMap count => (TypedSpeciesComposition.start a k f le mem (.map .undef)).bind fun args =>
    direct (expect a k f args .testError (some count))

theorem command_iff {cmd : Cmd} (ready : Prepared a.sample k f le mem) :
    Flow.Runs vm (command a k f le mem cmd) (h,u) () (t,z) ↔
    Action a k f le mem h cmd t ∧ u = z := by
  cases cmd with
  | change e =>
    rw [command,direct_iff,edit_iff]
    constructor
    · exact fun ⟨ok,same⟩ => ⟨.changed ok,same⟩
    · rintro ⟨ok,same⟩; cases ok with | changed step => exact ⟨step,same⟩
  | invoke op bad =>
    rw [command,start_then ready]
    constructor
    · rintro ⟨args,began,rest⟩
      obtain ⟨run,same⟩ := direct_iff.mp rest
      exact ⟨.attempted (TypedSpecies.lookup _ _) began (expect_iff.mp run).1,same⟩
    · rintro ⟨ok,same⟩
      cases ok with
      | attempted _ began made =>
        exact ⟨_,began,direct_iff.mpr ⟨expect_iff.mpr ⟨made,rfl⟩,same⟩⟩
  | countMap count =>
    rw [command,start_then ready]
    constructor
    · rintro ⟨args,began,rest⟩
      obtain ⟨run,same⟩ := direct_iff.mp rest
      obtain ⟨made,noCalls⟩ := expect_iff.mp run
      have zero : 0 = count := of_decide_eq_true noCalls
      exact ⟨.counted (TypedSpecies.lookup _ _) began made rfl zero.symm,same⟩
    · rintro ⟨ok,same⟩
      cases ok with
      | counted _ began made _ zero =>
        subst count
        exact ⟨_,began,direct_iff.mpr ⟨expect_iff.mpr ⟨made,rfl⟩,same⟩⟩

end JsProof.Test262.TypedSpeciesGateComposition

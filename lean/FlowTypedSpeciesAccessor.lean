import FlowTypedSpeciesCreate
import FlowClassOrdinarySet
import FlowLinearGuard
import Test262TypedSpeciesEdit

/-! A getter records the receiver and argument list before delivering
a result. The logged heap is preserved even when the accessor throws. -/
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
variable {k : Element} {f : Factory} {le : Bool}
  {mem : Objects.DataViews.Bytes} {h t : Memory}

abbrev Code := Flow.Linear.Code Memory

def fire : Flow.OrdinaryAccess.Dispatcher TypedSpecies.State Empty Empty :=
  fun id receiver args => .read fun s =>
    let result := call id receiver args s
    .write result.2 (.done result.1)

theorem dispatches : Flow.OrdinaryAccess.Dispatches machine fire call := by
  intro id receiver args s v u
  rw [fire,Flow.Runs.read_iff,Flow.Runs.write_iff,Flow.Runs.done_iff]
  dsimp only
  cases call id receiver args s
  rw [Option.some.injEq,Prod.mk.injEq]

theorem recorded {id receiver args answer}
    (ran : Flow.Runs machine (fire id receiver args) h answer t) :
    t.extra.calls = h.extra.calls ++ [⟨id,receiver,args⟩] ∧ t.nodes = h.nodes := by
  have eq := Option.some.inj ((dispatches id receiver args).mp ran)
  have done := dispatch h id receiver args
  rw [eq] at done
  exact done

def locate : Site → Code Nat
  | .own => .done 0
  | .inherited => .done 1
  | .species =>
    (Flow.OrdinaryAccess.get fire 0 Objects.SpeciesConstructor.ctorKey (.object 0) 4).bind
      fun result => require (result = .normal (.object 3)) (.done 3)

theorem locate_iff {site : Site} {id : Nat} :
    Flow.Runs machine (locate site) h id t ↔ Located h site id t := by
  cases site with
  | own =>
    constructor
    · intro ran; cases ran; exact .own
    · intro ok; cases ok; exact .done
  | inherited =>
    constructor
    · intro ran; cases ran; exact .inherited
    · intro ok; cases ok; exact .done
  | species =>
    rw [locate,Flow.Runs.bind_iff]
    constructor
    · rintro ⟨_,u,access,checked⟩
      obtain ⟨rfl,done⟩ := Flow.Linear.require_iff.mp checked
      cases done
      exact .species (Objects.get_iff.mpr
        ((Flow.OrdinaryAccess.get_iff dispatches _ _ _ _).mp access))
    · intro ok
      cases ok with
      | species hit =>
        exact ⟨_,_,(Flow.OrdinaryAccess.get_iff dispatches _ _ _ _).mpr
          (Objects.get_iff.mp hit),Flow.Linear.require_iff.mpr ⟨rfl,.done⟩⟩

end JsProof.Test262.TypedSpeciesComposition

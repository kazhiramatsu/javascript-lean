import FlowTypedSpeciesDestinationSetup
import Test262TypedSpeciesDestination

/-! The direct harness and the resizable source view have different
roles. A zeroed source and a separate destination feed the same
constructor-length check as in the direct resize profile. -/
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

def Visit (p : TypedSpeciesDestination.Program) (le : Bool) (k : Element) :=
  Ready p k le ∧ TypedSpeciesMinimum.Failed (p.source k) k .resizable le zeros
    p.method.action (p.count k)

theorem visit_iff : Visit p le k ↔ Rejected p k le := by
  constructor
  · rintro ⟨setup,failed⟩
    have live := ready_iff.mp setup
    obtain ⟨began,pos⟩ := (TypedSpeciesMinimum.failed_iff live.filled).mp failed
    exact ⟨live,TypedSpecies.lookup _ _,began,TypedSpeciesMinimum.selected,
      TypedSpeciesMinimum.constructed _,TypedSpeciesMinimum.accepted _,
      TypedSpeciesMinimum.reason_iff.mpr pos,TypedSpeciesMinimum.insufficient_iff.mpr pos⟩
  · intro ok
    exact ⟨ready_iff.mpr ok.live,(TypedSpeciesMinimum.failed_iff ok.live.filled).mpr
      ⟨ok.schedule,TypedSpeciesMinimum.insufficient_iff.mp ok.thrown⟩⟩

def Passed (p : TypedSpeciesDestination.Program) :=
  ∀ (flags : Features), flags.direct = [.passthrough] ∧ ∀ half le,
    Visits (Visit p le) (p.family.elements half)

theorem passed_iff : Passed p ↔ TypedSpeciesDestination.Passed p :=
  ⟨fun all flags => ⟨(all flags).1,fun half le => visits_iff.mpr fun k member =>
      visit_iff.mp (visits_iff.mp ((all flags).2 half le) k member)⟩,
    fun all flags => ⟨(all flags).1,fun half le => visits_iff.mpr fun k member =>
      visit_iff.mpr (visits_iff.mp ((all flags).2 half le) k member)⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedSpeciesDestination.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,passed_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,passed_iff.mpr x⟩⟩

theorem passBoth {raw header body : String} {ts : TypedSpeciesDestination.Tokens}
    {p : TypedSpeciesDestination.Program}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify p = true) (strict : Bool) : Pass strict (script strict raw) :=
  pass_iff.mpr (TypedSpeciesDestination.passBoth bind comment lex parsed ok strict)

end JsProof.Test262.TypedSpeciesDestinationComposition

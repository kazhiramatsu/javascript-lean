import FlowTypedSpeciesCountRun
import Test262TypedSpeciesCount

/-! The method's requested count and the returned view's public
length are checked separately. The receiver and arguments remain
available in the final constructor heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedSpeciesCountComposition
open TypedSpecies (Memory original customId outputBuffer)
open TypedSpeciesCount
open TypedSpeciesComposition (Code Loop idle)
open Objects.TypedArrays (Element Witness)
open TypedArrayFamily (Factory)
open TypedArrayIndex (Prepared)
open ByteConversions (Column)
open Objects.ArrayCallback (Method Invocation)
open Objects.DataViews (Bytes)
open Flow.Linear (machine effect fetch require)
variable {a : TypedSpecies.Input} {k : Element} {f : Factory} {le : Bool}
  {mem : Bytes} {h t : Memory} {u z : Loop} {fn : Body} {m : Method} {xs : Column}
open TypedSpeciesRegionArgs (capture stored)
open TypedSpeciesDefault (fresh fresh_length)
open TypedSpeciesComposition (allocate allocate_iff transfer realizes matches_image)
variable {n needed : Nat} {op : Operation} {ys : Column}
open TypedArrayStates (Layout target)
open Objects.TypedArrays.Species (number)

def observe (a : TypedSpecies.Input) (k : Element) (f : Factory) (le : Bool)
    (mem : Bytes) (op : Operation) (needed n : Nat) : Action Unit :=
  (run a k f le mem n op).bind fun xs => direct <|
    require (xs.length = needed) <|
      fetch (TypedArrayBrands.enter ((Layout.mk k 0 (some n)).store (.live (n*k.bytes)))
        target [] .length) fun result =>
          require (result = .returned (number n)) (.done ())

def Seen (a : TypedSpecies.Input) (k : Element) (f : Factory) (le : Bool)
    (mem : Bytes) (op : Operation) (needed n : Nat) :=
  Flow.VM.Trace vm.expand (Flow.VM.start (observe a k f le mem op needed n) (stored,idle))
    (Flow.VM.start (.done ()) (capture (callArgs needed) stored,idle))

theorem demand (done : Applied a k f le mem n op xs) : Created a k f xs.length n := by
  cases done with
  | mapping made image _ => rw [map_length image]; exact made
  | keeping _ made _ => exact made
  | slice made _ => exact made

theorem seen_iff (ready : Prepared a.sample k f le mem) :
    Seen a k f le mem op needed n ↔ Observed a k f le mem op needed n := by
  rw [Seen,Flow.VM.execution_iff,observe,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨xs,⟨s,u⟩,ran,rest⟩
    obtain ⟨applied,_,_⟩ := (run_iff ready).mp ran
    obtain ⟨size,_⟩ := Flow.Linear.require_iff.mp (direct_iff.mp rest).1
    exact ⟨TypedSpecies.lookup _ _,size ▸ demand applied,_,size,applied⟩
  · rintro ⟨_,made,xs,rfl,applied⟩
    refine ⟨xs,(_,idle),(run_iff ready).mpr ⟨applied,rfl,rfl⟩,
      direct_iff.mpr ⟨Flow.Linear.require_iff.mpr ⟨rfl,?_⟩,rfl⟩⟩
    rw [made.getter,fetch]
    exact Flow.Linear.require_iff.mpr ⟨rfl,.done⟩

def trial (a : TypedSpecies.Input) (k : Element) (f : Factory) (le : Bool)
    (mem : Bytes) (x : Trial) :=
  ∃ count, Seen a k f le mem x.action count x.size

theorem trial_iff {x : Trial} (ready : Prepared a.sample k f le mem) :
    trial a k f le mem x ↔ Ran a k f le mem x :=
  ⟨fun ⟨_,seen⟩ => ⟨_,(seen_iff ready).mp seen⟩,fun ⟨_,haveRun⟩ => ⟨_,(seen_iff ready).mpr haveRun⟩⟩

end JsProof.Test262.TypedSpeciesCountComposition

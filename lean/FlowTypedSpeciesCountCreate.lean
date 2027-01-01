import FlowTypedSpeciesCountBody
import FlowTypedSpeciesReturn
import FlowTypedSpeciesWrites
import FlowLinearIsolate
import Test262TypedSpeciesCountStore

/-! The constructor receives the minimum length. It may supply a larger
array. Only cells emitted by the callback are written into its buffer. -/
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

def create (a : TypedSpecies.Input) (k : Element) (f : Factory) (needed n : Nat) :
    Action Unit :=
  let dst := fresh k n
  direct <| (allocate customId (.size needed) dst (capture (callArgs needed))
    (original a k f)).bind fun result =>
      require (result = .normal dst) (.done ())

theorem create_iff :
    Flow.Runs vm (create a k f needed n) (stored,u) () (t,z) ↔
    Created a k f needed n ∧ t = capture (callArgs needed) stored ∧ u = z := by
  rw [create]
  dsimp only
  rw [direct_iff,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨_,_,ran,rest⟩,same⟩
    obtain ⟨rfl,done⟩ := Flow.Linear.require_iff.mp rest
    cases done
    have built := allocate_iff.mp ran
    obtain ⟨size,visible,large⟩ := (Objects.TypedArrays.Species.produced built).1.1
    cases Option.some.inj (visible.symm.trans (fresh_length ..))
    have witness := allocated a k f (n := n) (count := needed) large
    have eq := (Prod.mk.inj (Objects.TypedArrays.Species.unique built witness.species)).2
    subst t
    exact ⟨⟨large,built,rfl,fresh_length ..,getter ..⟩,rfl,same⟩
  · rintro ⟨made,rfl,rfl⟩
    exact ⟨⟨_,_,allocate_iff.mpr made.species,Flow.Linear.require_iff.mpr ⟨rfl,.done⟩⟩,rfl⟩

def write (k : Element) (le : Bool) (mem : Bytes) (n : Nat) (xs : Column) :
    Action Column :=
  direct <| (Flow.Linear.isolate (blank mem) (transfer (fresh k n) le 0 xs)).bind
    fun _ => .done xs

theorem write_iff :
    Flow.Runs vm (write k le mem n xs) (h,u) ys (t,z) ↔
    (∃ post, Populated k n le xs mem post) ∧ xs = ys ∧ h = t ∧ u = z := by
  rw [write,direct_iff,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟩,bytes⟩,_,ran,last⟩,same⟩
    cases last
    obtain ⟨steps,eq⟩ := Flow.Linear.isolate_iff.mp ran
    have writes := matches_image steps (TypedFill.identical _) (fun _ => rfl)
    refine ⟨⟨bytes,writes,?_⟩,rfl,eq,same⟩
    intro j ne i
    rw [outside writes ne i,blank,ite_eq_right ne]
  · rintro ⟨⟨bytes,written,_⟩,rfl,rfl,rfl⟩
    obtain ⟨actual,ran,_⟩ := realizes written (TypedFill.identical _)
    exact ⟨⟨((),actual),h,Flow.Linear.isolate_iff.mpr ⟨ran,rfl⟩,.done⟩,rfl⟩

end JsProof.Test262.TypedSpeciesCountComposition

import FlowTypedSpeciesIdentityStore
import FlowTypedSpeciesCountCreate

/-! The constructor can replace its preallocated receiver. Keep the
returned identity, event and post-call counter in one execution. -/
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

def construct (a : TypedSpecies.Input) (k : Element) (f : Factory) (d : Destination)
    (args : Arguments) (w : Witness) (extra : Bool) : Action Unit :=
  direct <| (allocate customId args w (d.call args extra) (original a k f)).bind fun r =>
    require (r = .normal w) <| .read fun post =>
      require (w.id = resultId ∧ w.id ≠ receiverId ∧ post.extra.counter = d.log) (.done ())

theorem construct_iff :
    Flow.Runs vm (construct a k f d args w extra) (stored,u) () (b,z) ↔
    Returned a k f d args w extra ∧ b = d.call args extra stored ∧ u = z := by
  rw [construct,direct_iff,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨_,_,made,more⟩,same⟩
    obtain ⟨rfl,inspected⟩ := Flow.Linear.require_iff.mp more
    obtain ⟨⟨id,distinct,count⟩,done⟩ :=
      Flow.Linear.require_iff.mp (Flow.Runs.read_iff.mp inspected)
    cases done
    have built := allocate_iff.mp made
    have sufficient := (Objects.TypedArrays.Species.produced built).1
    have canonical := TypedSpeciesDefault.produced
      TypedSpeciesRegionArgs.installed.chosen sufficient (d.call args extra)
    have eq := (Prod.mk.inj (Objects.TypedArrays.Species.unique built canonical)).2
    subst b
    exact ⟨⟨built,id,distinct,by cases d <;> rfl,count⟩,rfl,same⟩
  · rintro ⟨made,rfl,rfl⟩
    exact ⟨⟨_,_,allocate_iff.mpr made.output,Flow.Linear.require_iff.mpr ⟨rfl,.read
      (Flow.Linear.require_iff.mpr ⟨⟨made.identity,made.distinct,made.count⟩,.done⟩)⟩⟩,rfl⟩

def contents (k : Element) (le : Bool) (mem : Bytes) (d : Destination) (xs ys : Column) :
    Action Unit :=
  direct <| (Flow.Linear.isolate (blank mem) (verifyData k le d xs ys)).bind fun _ => .done ()

theorem contents_iff :
    Flow.Runs vm (contents k le mem d xs ys) (h,u) () (b,z) ↔
    (∃ post, Stored k le mem xs d (fresh k (d.length xs.length)) post ∧
      Observed (fresh k (d.length xs.length)) le post ys) ∧ h = b ∧ u = z := by
  rw [contents,direct_iff,Flow.Runs.bind_iff,← data_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟩,last⟩,_,data,done⟩,same⟩
    cases done
    obtain ⟨ran,eq⟩ := Flow.Linear.isolate_iff.mp data
    exact ⟨⟨last,ran⟩,eq,same⟩
  · rintro ⟨⟨last,ran⟩,rfl,rfl⟩
    exact ⟨⟨((),last),h,Flow.Linear.isolate_iff.mpr ⟨ran,rfl⟩,.done⟩,rfl⟩

end JsProof.Test262.TypedSpeciesIdentityComposition

import Test262TypedSpeciesRead

/-!
Prove source construction for every factory, element, byte order,
and both Float16 configurations. The unrestricted helper case assumes
the host did not add the draft immutable-buffer factory. Passthrough
uses the explicit helper selection regardless of that host feature.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSpecies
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

abbrev Claim := Element → Factory → Bool → DataViews.Bytes → Prop

inductive Factories (a : Input) (body : Claim) (half le : Bool) : List Factory → Prop where
  | nil : Factories a body half le []
  | next : Visits (fun k => ∃ mem, Prepared a.sample k f le mem ∧ body k f le mem)
      (a.family.elements half) →
      Factories a body half le fs → Factories a body half le (f::fs)

def Complete (a : Input) (body : Claim) (direct : Bool) : Prop :=
  ∀ (flags : Features), (direct = false → flags.immutable = false) →
    ∀ half le, Factories a body half le (if direct then flags.direct else flags.factories)

theorem selected (a : Input) (flags : Features) (direct : Bool)
    (mode : direct = false → flags.immutable = false)
    (member : f ∈ (if direct then flags.direct else flags.factories)) :
    f ∈ a.sample.options flags := by
  cases direct with
  | false =>
    rw [Input.sample,TypedCallback.selected a.base flags (mode rfl)]
    exact member
  | true =>
    rw [ite_eq_left rfl,TypedArrayFamily.Features.only_passthrough] at member
    cases List.mem_singleton.mp member
    obtain ⟨iterable,resizable,immutable⟩ := flags
    cases iterable <;> cases resizable <;> cases immutable <;> exact .head _

theorem complete {a : Input} {body : Claim} {direct : Bool} (good : a.valid = true)
    (build : ∀ k f le mem, Prepared a.sample k f le mem → body k f le mem) :
    Complete a body direct := by
  intro flags mode half le
  generalize folded : (if direct then flags.direct else flags.factories) = fs
  have covered : ∀ f ∈ fs, f ∈ a.sample.options flags := by
    intro f member
    rw [← folded] at member
    exact selected a flags direct mode member
  clear folded
  induction fs with
  | nil => exact .nil
  | cons f fs ih =>
    refine .next (TypedArrayFamily.visits_iff.mpr ?_) (ih fun x h => covered x (.tail f h))
    intro k contains
    obtain ⟨mem,ready⟩ := TypedArrayIndex.prepared (Bool.and_eq_true_iff.mp good).1
      contains (covered f (.head _)) le
    exact ⟨mem,ready,build _ _ _ _ ready⟩
end JsProof.Test262.TypedSpecies

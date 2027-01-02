import JModelTypedMixTransfer
import JModelGroupedSource

/-!
Preserve the staged spelling evidence and both assertion tables.
Record the installed factory roster and the element order used for
every typed-array trial under each byte order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.TypedMixFile
open Test262 Objects Test262.TypedMixedSet
open Objects.TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features)
open DataViews (Bytes)
open TypedSetGate.Id (typedSrc)
open TypedSetTablesComposition (Written written_iff)
open TypedRegionComposition (construct construct_iff)
open AsyncMachine (Ends)
open Flow.Linear (Code effect)
open TypedMixTransfer (Trial trial_iff checkView checked)
open TypedMixAlias (Probe probe_iff)
open TypedArrayFamily (visits_iff)
open TypedSetTables (Policy)
variable {p : TypedMixedSet.Program} {le half : Bool} {fs : List Factory}

theorem every_iff {α : Type} {P : α → Prop} {xs : List α} :
    TypedSpan.Every P xs ↔ ∀ x ∈ xs, P x := by
  refine ⟨?_,TypedSpan.every⟩
  intro ok
  induction xs with
  | nil => exact fun _ h => nomatch h
  | cons x tail ih =>
    intro y mem
    cases mem with
    | head => exact ok.1
    | tail _ rest => exact ih ok.2 _ rest

def Schedule (p : TypedMixedSet.Program) (le half : Bool) (fs : List Factory) :=
  let kinds := Family.numeric.elements half
  Ends (TypedArrayVisits.table (checkView p le) kinds fs) ()
    (TypedArrayVisits.expected kinds fs) () ∧
  ∀ f ∈ fs, ∀ e ∈ kinds, Trial p e le f

theorem schedule_iff : Schedule p le half fs ↔
    TypedSpan.Every (fun f => TypedArrayFamily.Visits (fun e => Completed p e le f)
      (Family.numeric.elements half)) fs := by
  rw [every_iff]
  constructor
  · rintro ⟨_,ran⟩ f hf
    exact visits_iff.mpr (fun e he => trial_iff.mp (ran f hf e he))
  · intro all
    have ran := fun f hf e he => trial_iff.mpr (visits_iff.mp (all f hf) e he)
    exact ⟨TypedArrayVisits.all_steps.mpr (fun f hf e he => checked (ran f hf e he)),ran⟩

def Evidence (p : TypedMixedSet.Program) :=
  unique p.tables.little = true ∧ unique p.tables.big = true ∧
  (∀ le, Probe le) ∧ ∀ flags : Features, ∀ half le, Schedule p le half (Policy.mutable.visits flags)

theorem evidence_iff : Evidence p ↔ TypedMixedSet.Passed p := by
  constructor
  · rintro ⟨l,r,probe,run⟩
    exact ⟨l,r,fun le => probe_iff.mp (probe le),
      fun flags half le => schedule_iff.mp (run flags half le)⟩
  · intro ok
    exact ⟨ok.little,ok.big,fun le => probe_iff.mpr (ok.detect le),
      fun flags half le => schedule_iff.mpr (ok.complete flags half le)⟩

theorem file {W Q R : Type} (sys : Flow.System W Q R) (s : W)
    {strict : Bool} {src : String} :
    TypedMixedSet.Staged.Pass strict src ↔
      Files.groupedSource sys s readPiece grouped strict src Evidence := by
  rw [Files.grouped_source_iff]
  exact ⟨fun ⟨a,b,x,q,h,k,spell,parse,ok⟩ => ⟨a,b,x,q,h,k,spell,parse,evidence_iff.mpr ok⟩,
    fun ⟨a,b,x,q,h,k,spell,parse,ok⟩ => ⟨a,b,x,q,h,k,spell,parse,evidence_iff.mp ok⟩⟩

end JsProof.JSCert.Registered.TypedMixFile

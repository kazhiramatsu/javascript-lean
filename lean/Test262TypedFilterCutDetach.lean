import Test262TypedFilterCutResult

/-!
Host detachment after the first Get. Every later captured index is missing regardless of factory. Mutable selection agrees with the explicit immutable exclusion in the helper.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedFilterCut
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts FamilyZero)
open TypedCallback.Read (binding same raises finish method family)
open TypedArrayStates (Layout target targetId bufferId callbackId)
open TypedArrayBrands (Entry resolve enter)
open TypedSpan (Every every)
open TypedCtorNew (Source Made)
open TypedArrays.Callback (Plan Traversal)
open ArrayCallback (Method Invocation Trail Event)


open TypedAnswer (Seed)
open TypedColumn (normalize Writes)
open TypedSameType (Independent Stored)
open TypedSpeciesDefault (fresh fresh_length)
open DataViews (History)

open TypedWith (Image fetches)
open TypedSpecies (resultId)
open TypedTransform.Projection (Creates creates)

def Case.seed : Case → Source
  | .number | .first => .count 2
  | .detach | .shrink => .list true [.big 1,.big 2,.big 3]

theorem Case.via (c : Case) : c.seed.via = true := by cases c <;> rfl

def Case.ready (k : Element) (c : Case) :=
  c.seed.valid k && decide (c.seed.cells k = c.input ∧ c.input.length ≤ 10) && c.outcome k

def opening : TypedAnswer.Trial := ⟨.filter,.fixed .undef,.undef,none,none⟩

def off (a : Snapshot) : Snapshot := {a with record:={a.record with capacity:=.detached}}

theorem missing {a : Snapshot} {i : Nat} (small : i < 10) :
    fetches (off a) i .undef := by
  intro S call h fuel
  exact (TypedArrayIndex.detached_absent (a:=off a)
    (TypedSearch.key_proof small).canonical rfl h fuel).2.2 call _

theorem roster (f : Features) :
    TypedArraySetup.factories .mutable f = ({f with immutable:=false}).factories := by
  obtain ⟨a,b,c⟩ := f
  cases a <;> cases b <;> cases c <;> rfl

def Detached (c : Case) (k : Element) (f : Factory) (le : Bool) :=
  let s := c.seed.sample k
  let q := s.request
  let l := q.layout k f
  ∃ mem, Made c.seed k f le mem ∧ TypedAnswer.Opens opening l (q.capacity k) ∧
    TypedCtorNew.Access l (q.capacity k) .buffer (.object bufferId) ∧
    TypedArraySetup.Detached l (q.capacity k) ∧
    Finished c (s.snapshot k f le mem) (off (s.snapshot k f le mem))

theorem detached {c : Case} {k : Element} {f : Factory} {flags : Features}
    (valid : c.ready k = true) (selected : f ∈ TypedArraySetup.factories .mutable flags)
    (le : Bool) : Detached c k f le := by
  rw [Case.ready,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at valid
  obtain ⟨⟨ok,eq,small⟩,result⟩ := valid
  have chosen : f ∈ TypedCtorNew.options c.seed.via {flags with immutable:=false} := by
    rw [roster] at selected
    rw [Case.via]
    exact selected
  obtain ⟨mem,made⟩ := TypedCtorNew.made (flags:={flags with immutable:=false}) ok
    (fun _ => rfl) chosen le
  have validated := TypedArraySetup.in_bounds (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp ok).1).1 f
  have view := made.columns
  rw [eq] at view
  let a := (c.seed.sample k).snapshot k f le mem
  have source : Image a c.input := ⟨view.1,TypedSpan.indexed view.1 small view.2⟩
  have few : c.count ≤ 10 := by cases c <;> decide
  have total : Checked c a (off a) :=
    checked source rfl ⟨rfl,rfl⟩ (fun _ _ hi => missing (Nat.lt_of_lt_of_le hi few))
  have fresh : Independent (off a).record c.kept.length :=
    ⟨show targetId ≠ resultId by decide,show bufferId ≠ TypedSpecies.outputBuffer by decide⟩
  exact ⟨mem,made,TypedAnswer.opens _ validated,made.getters.2,TypedArraySetup.detach _ _,
    finished total fresh result⟩
end JsProof.Test262.TypedFilterCut

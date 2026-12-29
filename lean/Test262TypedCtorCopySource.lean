import Test262TypedCtorCopyBytes

/-!
Resolve each conditional by concrete constructor object identity.
A source can be created directly or through any mutable factory.
All admitted factories produce the same zero-valued view.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorCopy
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits address)
open TypedArrayStates (Layout targetId bufferId)
open TypedArrayIndex (Sample Prepared Snapshot)
open TypedArrays.Construction (Geometry Initialized)
open TypedArrays.Species (big)
open TypedSpeciesDestination (zero zero_filled)
open DataViews (Bytes zeros)
open KeyedTable.Read (take word datum Reader Atom)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises same finish)
open TypedCtorProto.Read (small ending)

open TypedCtorNew (options)
open TypedArraySetup (built)

def sourceKind (p : Program) (e : Element) :=
  match p.donor with
  | .fixed => Element.int8
  | .other a b => if address .constructor e = address .constructor a then b else a
  | _ => e

def sample (p : Program) (e : Element) : Sample :=
  let k := sourceKind p e
  ⟨if big k then .big else .numeric,p.via,false,false,List.replicate p.count (zero k)⟩

def source (p : Program) (e : Element) (f : Factory) :=
  (sample p e).record (sourceKind p e) f

def SourceReady (p : Program) (e : Element) (f : Factory) (le : Bool) : Prop :=
  let k := sourceKind p e
  Prepared (sample p e) k f le zeros ∧
  TypedCtorNew.Projected k ((sample p e).snapshot k f le zeros) ∧
  (source p e f).length = some p.count ∧
  (source p e f).id ≠ destination ∧
  (source p e f).view.buffer ≠ destination+1

variable {p : Program} {e : Element} {f : Factory} {le : Bool} {flags : Features}

theorem options_match (p : Program) (e : Element)
    (off : p.via = true → flags.immutable = false) :
    (sample p e).options flags = options p.via flags := by
  change (if p.via then TypedArraySetup.factories .mutable flags else flags.direct) = _
  cases mode : p.via with
  | false => rfl
  | true =>
    obtain ⟨it,resize,imm⟩ := flags
    have no : imm = false := off mode
    cases no
    cases it <;> cases resize <;> rfl

theorem prepared (small : p.count ≤ 4096) (e : Element)
    (off : p.via = true → flags.immutable = false)
    (member : f ∈ options p.via flags) (le : Bool) : SourceReady p e f le := by
  let k := sourceKind p e
  have len : (sample p e).cells.length = p.count := List.length_replicate
  have selected : f ∈ (sample p e).options flags := by
    rw [options_match p e off];exact member
  have ok : (sample p e).request.ok k = true := by
    rw [Sample.request,len]
    cases (sample p e).via <;>
      exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true small,rfl⟩
  have size := TypedArrayIndex.length ok f
  exact ⟨⟨built ok (TypedArrayIndex.chosen selected),size,
    zero_filled _ _ _ _,(fun h => by cases h),(fun h => by cases h)⟩,
    TypedCtorNew.projected _ _ rfl,size.trans (congrArg some len),
    show targetId ≠ destination by decide,show bufferId ≠ destination+1 by decide⟩

theorem kind (p : Program) (e : Element) (f : Factory) :
    (source p e f).view.element = sourceKind p e := rfl

theorem direct_choice {a b : Element} (isOther : p.donor = .other a b)
    (same : address .constructor e = address .constructor a) :
    sourceKind p e = b := by rw [sourceKind,isOther];exact ite_eq_left same

theorem other_choice {a b : Element} (isOther : p.donor = .other a b)
    (ne : address .constructor e ≠ address .constructor a) :
    sourceKind p e = a := by rw [sourceKind,isOther];exact ite_eq_right ne
end JsProof.Test262.TypedCtorCopy

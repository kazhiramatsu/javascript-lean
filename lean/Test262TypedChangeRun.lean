import Test262TypedChangeCopy

/-!
Resolve the built-in and validate the typed receiver before copying.
The callback route checks callability before ValidateTypedArray.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedChange
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open DataViews (Bytes History Encoding Update Admits replay)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding same raises finish)
open TypedArrays.Replacement (Plan Checked plan)
open TypedColumn (normalize Writes Normalized)
open TypedArrayStates (Layout target targetId bufferId callbackId)
open TypedWith (Image fetches Copied)
open TypedSameType (Independent Stored)
open TypedSpeciesDefault (fresh)
open TypedArrayBrands (Entry resolve enter)
open TypedSpan (Every every)
open TypedCtorNew (Source Made)
open TypedArrays.Order (InOrder)

open TypedArrayFamily (projection address)
open TypedArrayBrands (checkReceiver)

def Opens (op : Action) (l : Layout) (n : Nat) :=
  let h := projection l.kind .prototype (.named op.name)
  let k := TypedArrayProperties.propertyKey (.named op.name)
  let state := l.store (.live n)
  (∀ fn : Calls Unit, Get fn h (address .prototype l.kind) k target 2
    (.normal (.object op.entry.id),h)) ∧
  TypedArrayBrands.call state (.object op.entry.id) target op.args =
    enter state target op.args op.entry.route ∧
  enter state target op.args op.entry.route = none ∧
  TypedArrays.validate state.slots state.load target = .normal (l.record (.live n))

theorem opens (op : Action) {l : Layout} {n : Nat} (fits : l.view.Fits n) : Opens op l n := by
  have pair := TypedArrayStates.inherited_method op.installed l (.live n) op.args
  have live := TypedArrayStates.live fits
  have check : checkReceiver (l.store (.live n)) target = none := by
    rw [checkReceiver,live]
  refine ⟨pair.1,pair.2,?_,live⟩
  cases op with
  | reverse | replace _ _ => exact check
  | sort desc => cases desc <;> exact check

def Invoked (r : Row) (e : Element) (f : Factory) (le : Bool) :=
  let s := r.origin.source.sample e
  Opens r.op (s.request.layout e f) (s.request.capacity e) ∧
  ∃ mem : Bytes, Made r.origin.source e f le mem ∧
    Image (s.snapshot e f le mem) r.origin.cells ∧
    Answer r (s.snapshot e f le mem)

theorem invoke {r : Row} {e : Element} {half : Bool} {f : Factory} {flags : Features}
    (valid : r.valid = true) (seen : e ∈ Family.numeric.elements half)
    (off : r.origin.source.via = true → flags.immutable = false)
    (selected : f ∈ TypedCtorNew.options r.origin.source.via flags) (le : Bool) :
    Invoked r e f le := by
  have eligible := ((Family.numeric.admitted e half).mp seen).1
  have included := (Family.numeric.admitted e true).mpr ⟨eligible,.inl rfl⟩
  rw [Row.valid,Bool.and_eq_true,decide_eq_true_eq] at valid
  obtain ⟨⟨short,run⟩,all⟩ := valid
  have pair := (checked_all _ _).mp all e included
  rw [Row.accept,Bool.and_eq_true,decide_eq_true_eq] at pair
  obtain ⟨ok,exact⟩ := pair
  obtain ⟨mem,made⟩ := TypedCtorNew.made (flags:=flags) ok off selected le
  let a := (r.origin.source.sample e).snapshot e f le mem
  have view := made.columns
  rw [Origin.actual] at view
  have image : Image a r.origin.cells := ⟨view.1,TypedSpan.indexed view.1 short view.2⟩
  have free : Independent a.record r.origin.cells.length :=
    ⟨show targetId ≠ TypedSpecies.resultId from by decide,
     show bufferId ≠ TypedSpecies.outputBuffer from by decide⟩
  have request := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  exact ⟨opens _ (TypedArraySetup.in_bounds request f),mem,made,image,
    answered image short free run exact⟩
end JsProof.Test262.TypedChange

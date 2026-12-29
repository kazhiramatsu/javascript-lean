import Test262TypedWithRun

/-!
Bind each callback to its typed source and concrete method. Saved
length, conversion, copying and exception state hold in either byte
order for every selected numeric constructor and mutable factory.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWith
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

open TypedSearch (Data physical)
open TypedSameType (Independent)

open TypedSpan (Every every)
open TypedArrayBrands (Entry resolve)
open TypedArrayStates (Layout)

def method : Entry := ⟨33,.prototype,"with",2,.validate⟩

theorem lookup (l : Layout) (cap : TypedArrays.Capacity) :
    TypedRange.Lookup "with" method l cap := by
  have installed : resolve .prototype "with" = some method := rfl
  exact ⟨(TypedArrayStates.inherited_method installed l cap []).1,
    fun xs => (TypedArrayStates.inherited_method installed l cap xs).2⟩

def Program.cells (p : Program) := p.source.items .numeric

def verify (area : Area) (p : Program) :=
  decide (p.area = area ∧ p.calls ≠ [] ∧ p.cells.length ≤ 10) &&
  (Family.numeric.elements true).all p.source.source.valid &&
  schedule p.mode p.cells start p.calls

def Invoked (p : Program) (e : Element) (f : Factory) (le : Bool) :=
  let d := p.source
  let req := (d.source.sample e).request
  TypedRange.Lookup "with" method (req.layout e (d.factory f)) (.live (req.capacity e)) ∧
  ∃ bytes : Bytes, TypedCtorNew.Made d.source e (d.factory f) le bytes ∧
    TypedSearch.Slot d e f false (physical d e f le bytes) ∧
    Image (physical d e f le bytes) p.cells ∧
    Replayed (physical d e f le bytes) p.mode start p.calls

structure Passed (area : Area) (p : Program) : Prop where
  profile : p.area = area
  nonempty : p.calls ≠ []
  logging : p.mode = .order → log (advance p.mode start) = [str "index",str "value"]
  all : ∀ flags : Features, flags.immutable = false → ∀ half le,
    Every (fun f => Visits (fun e => Invoked p e f le) (Family.numeric.elements half)) flags.factories

theorem verified {p : Program} {area : Area} (ok : verify area p = true) : Passed area p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨which,nonempty,small⟩,legal⟩,run⟩ := ok
  refine ⟨which,nonempty,fun order => by rw [order];exact order_log,?_⟩
  intro flags off half le
  refine every fun f member => TypedArrayFamily.visits_iff.mpr fun e ctor => ?_
  have eligible := ((Family.numeric.admitted e half).mp ctor).1
  have included := (Family.numeric.admitted e true).mpr ⟨eligible,.inl rfl⟩
  have source := (checked_all _ _).mp legal e included
  have fixed := TypedSearch.member (m:=.all) (flags:=flags) (f:=f) (fun _ => off) member
  obtain ⟨bytes,ready⟩ := TypedSearch.Data.prepared (d:=p.source) (flags:=flags) fixed source le
  have view := TypedSearch.stored ready (p.source.corresponds (.inl rfl) eligible)
  have image : Image (physical p.source e f le bytes) p.cells :=
    ⟨view.size,TypedSpan.indexed view.size small view.reads⟩
  have separate : Independent (physical p.source e f le bytes).record p.cells.length :=
    ⟨show TypedArrayStates.targetId ≠ TypedSpecies.resultId from by decide,
     show TypedArrayStates.bufferId ≠ TypedSpecies.outputBuffer from by decide⟩
  exact ⟨lookup _ _,bytes,ready,TypedSearch.slot ready false,image,
    replayed image small separate included run⟩

def Pass (area : Area) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse area ts = some p ∧ Passed area p

theorem passBoth {area : Area} {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse area ts = some p)
    (checked : verify area p = true) (mode : Bool) : Pass area mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedWith

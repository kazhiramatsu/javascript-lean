import Test262TypedReverseRegion
import Test262TypedArrayOrdinaryKeys
import Test262SymbolJournal

/-!
Ordinary writes on a typed receiver use fresh property names. A single symbol
is shared by all helper calls, independently of the prior registry and pool.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedInPlaceSurface
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Mirror (window upper exchange)
open TypedArrayIndex (Snapshot region successive)
open TypedColumn (Writes Normalized lane)
open ByteConversions (Column atIndex)
open DataViews (Update History Encoding Admits replay)
open TypedSearch (KeyProof)
open TypedSwaps (Row Cells Blank Common Complete Steps)
open TypedArrayFamily (Family Features Factory Visits)
open TypedArrayStates (Layout bufferId targetId target secondId)
open TypedArrayBrands (Entry resolve number)
open TypedSpan (Every every)
open KeyedTable.Read (take word text datum Reader)
open JsProof.Test262.Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding same finish nat family)
open TypedArrayIndex (Classified fetch)
open TypedArrayOrdinary (allowed allowed_iff)
open TypedCtorNew (Source Made)
open TypedColumn (ready built witness input normalize)

structure Fields where
  foo : Datum
  bar : Datum
  tag : Datum
  deriving Repr, Lean.ToExpr, DecidableEq

def propA := key "foo"
def propB := key "bar"
def symbol (i : SymbolId) := Key.symbol i

def Issued (prior : Symbols.Pool) (d : Text) :=
  Symbols.find (.localId 0 (some d)) (Symbols.replay prior [.create (some d)]) =
    some (Symbols.next prior) ∧
  (∀ x i, Symbols.find x prior = some i → i ≠ Symbols.next prior) ∧
  (∀ k : Symbols.Constant, k.id ≠ Symbols.next prior)

theorem issued {prior : Symbols.Pool} (ok : Symbols.Earlier prior) (d : Text) : Issued prior d := by
  obtain ⟨fresh,distinct⟩ := Symbols.creates_fresh ok [] (some d)
  exact ⟨fresh,distinct,fun k => Symbols.fresh_distinct k _ (Nat.le_add_right _ _)⟩

namespace Ordinary
open TypedArrayOrdinary (State call start)
abbrev Memory := TypedArrayOrdinary.Store

def base : Object := {prototype:=some 1}
def first (v : Fields) := base.put propA (.fresh (.primitive v.foo))
def next (v : Fields) := (first v).put propB (.fresh (.primitive v.bar))
def done (v : Fields) (i : SymbolId) := (next v).put (symbol i) (.fresh (.primitive v.tag))
def output (v : Fields) (i : SymbolId) : Memory := start.setNode 0 (done v i)

structure Added (v : Fields) (i : SymbolId) : Prop where
  names : allowed propA = true ∧ allowed propB = true ∧ allowed (symbol i) = true
  foo : Objects.Set call start 0 propA (.primitive v.foo) (.object 0) 4
    (.normal true,start.setNode 0 (first v))
  bar : Objects.Set call (start.setNode 0 (first v)) 0 propB (.primitive v.bar) (.object 0) 4
    (.normal true,start.setNode 0 (next v))
  tag : Objects.Set call (start.setNode 0 (next v)) 0 (symbol i) (.primitive v.tag) (.object 0) 4
    (.normal true,output v i)
  stableMethod : (done v i).own (key "reverse") = none ∧ (done v i).prototype = some 1

theorem added (v : Fields) (i : SymbolId) : Added v i :=
  ⟨⟨rfl,rfl,rfl⟩,Objects.set_iff.mpr rfl,Objects.set_iff.mpr rfl,Objects.set_iff.mpr rfl,rfl,rfl⟩

def Got (a : Snapshot) (h : Memory) (k : Key) (value : Datum) :=
  fetch call a h k (.object a.record.id) 4 = some (.normal (.primitive value),h)

def Projected (a : Snapshot) (v : Fields) (i : SymbolId) :=
  Got a (output v i) propA v.foo ∧
  Got a (output v i) propB v.bar ∧
  Got a (output v i) (symbol i) v.tag

theorem read {a : Snapshot} (id : a.record.id = 0) {k : Key} (ok : allowed k = true)
    {v : Fields} {i : SymbolId} {x : Datum} (own : (done v i).own k = some (.fresh (.primitive x))) :
    Got a (output v i) k x := by
  apply (TypedArrayOrdinary.typed_get (allowed_iff.mp ok).2 _).mpr
  rw [id]
  exact .get ⟨_,.own (o:=done v i) rfl own,.data⟩

theorem projected {a : Snapshot} (id : a.record.id = 0) (v : Fields) (i : SymbolId) :
    Projected a v i := by
  obtain ⟨f,b,s⟩ := (added v i).names
  exact ⟨read id f rfl,read id b rfl,read id s (Object.own_put _ _ _)⟩

end Ordinary
end JsProof.Test262.TypedInPlaceSurface

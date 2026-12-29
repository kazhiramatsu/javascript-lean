import Test262TypedCopyOffsetRealm
import ObjectTypedRangeAlias
import Test262TypedWindowAliasUpdate

/-!
The first comparison reads the receiver returned by copyWithin.
The second reads the original on the very same final backing store.
The unchanged prefix is an equality of words, without decoding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCopyOffset
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Window (Span Bound)
open TypedArrays.Ranges (Request Plan prepare copy live translate Changed Runs)
open ArrayRange (Copy)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories tracks)
open TypedArrayStates (Layout bufferId targetId)
open ByteConversions (Column atIndex)
open DataViews (Bytes)

open TypedStaticStore (record layout)
open TypedArrays.Region (Input Constructed)
open TypedArrays.Ranges (copy25 copy26 copy_placed stable_transfer)
open TypedSetCopy (Contents)
open TypedRange (Indexed coordinates machine start operations ordinary)

theorem moved {xs ys : Column} {w : Witness} {c : Copy} {len : Nat} {le : Bool} {h : Bytes}
    (part : Span) (before : Contents w le h xs)
    (seen : coordinates xs (translate part.first c) (live c len) 0 ys = true) :
    Contents w le (copy (part.view w.view) c len h) ys := by
  intro i v hit
  have source := TypedRange.coordinates_read seen hit
  rw [Nat.zero_add] at source
  refine Eq.trans ?_ (before _ _ source)
  unfold TypedArrayIndex.Snapshot.value
  exact congrArg (TypedArrayResize.format w.view.element).decode
    (TypedArrays.Ranges.copied_at part w.view c len h le i)

def base (p : Program) (e : Element) (f : Factory) := record p.input.length e f
def aliasView (p : Program) (e : Element) (f : Factory) := second p.input.length e f
def size (p : Program) := p.input.length-1

structure ChangedBoth (p : Program) (e : Element) (f : Factory)
    (le : Bool) (h t : Bytes) (c : Copy) : Prop where
  written : Changed (aliasView p e f).view c h (live c (size p)) t
  shifted : Changed (base p e f).view (translate 1 c) h (live c (size p)) t
  first : (TypedArrays.Transfer.lane (base p e f).view le 0).read t =
          (TypedArrays.Transfer.lane (base p e f).view le 0).read h
  both : copy25 (aliasView p e f).view c (size p) h = t ∧
         copy26 (aliasView p e f).view c (size p) h = t
  aliasLength : (aliasView p e f).length = some p.part.length
  aliasReads : Indexed (aliasView p e f) le t p.part
  sourceLength : (base p e f).length = some p.full.length
  sourceReads : Indexed (base p e f) le t p.full

def answered (p : Program) : Option (Outcome (List TypedRange.Event) Plan) → Bool
  | some (.normal (.copyWithin c len),_) =>
    decide (len = size p ∧ live c len = c.count ∧ p.full.length = p.input.length ∧
      p.part = p.full.drop 1) &&
    coordinates p.input (translate 1 c) (live c len) 0 p.full
  | _ => false

theorem changed {p : Program} {c : Copy} {e : Element} {f : Factory}
    {le : Bool} {h : Bytes}
    (prepared : TypedSetTables.Initialized .factory p.input e f le h)
    (inside : 1 ≤ p.input.length)
    (whole : live c (size p) = c.count) (same : p.full.length = p.input.length)
    (part : p.part = p.full.drop 1)
    (reads : coordinates p.input (translate 1 c) (live c (size p)) 0 p.full = true) :
    ChangedBoth p e f le h (copy (aliasView p e f).view c (size p) h) c := by
  let a := cut p.input.length f
  have full := moved (w:=base p e f) (c:=c) (len:=size p) a prepared.exact reads
  have source : (base p e f).length = some p.full.length := by rw [same];exact prepared.size
  have small : p.full.length ≤ 10 := by rw [same];exact prepared.small
  have aliasSize : (aliasView p e f).length = some p.part.length := by
    rw [part,List.length_drop,same]
    exact count inside e f
  refine ⟨copy_placed _ _ _ _,
    TypedArrays.Ranges.translated (cut:=a) (copy_placed _ _ _ _),
    TypedArrays.Ranges.before_window a _ _ _ _ _ 0 (Nat.zero_lt_succ 0),
    stable_transfer whole _ _,aliasSize,TypedRange.indexed aliasSize ?_ ?_,
    source,TypedRange.indexed source small full⟩
  · rw [part,List.length_drop]
    exact Nat.le_trans (Nat.sub_le _ _) small
  · rw [part]
    exact TypedWindowAlias.alias_load full a (targetId+1)
end JsProof.Test262.TypedCopyOffset

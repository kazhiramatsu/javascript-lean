import Test262TypedSortAdjustObserve
import Test262TypedSortAdjustOrder

/-!
Capture both the data and the original length before invoking the first
comparison. The method selection is the shared single-callable branch
of Selected. The comparison semantics here are relation and Steps,
not the pure comparison body of the older resize profile.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSortAdjust
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open IteratorResize (Buffer Region Image owner extent)
open IteratorResize.Read (nat width)
open KeyedTable.Read (take Reader Atom)
open ByteConversions (Column)
open IteratorResizeEdit (pack unpackCells transfer Packet)
open TypedArrayResize (format)
open TypedSortResize (full writes numbers observes)
open IteratorResizeCallback (emitted cells)
open Resizable (Block)
open TypedArrays.NatSort (scalar datum sign)
open TypedArrays.Order (Allowed Query)
open TypedSortResize (Seeded)
open DataViews (zeros)
open IteratorStable (empty)
open TypedRABBatch (validate)

def sourceBlock (e : Element) := extent e 4 zeros

def Fits (r : Region) (e : Element) :=
  (r.view e).offset % e.bytes = 0 ∧ (r.view e).Fits (4 * e.bytes)

structure Began (r : Region) (e : Element) (le : Bool) (b : Block) : Prop where
  target : Fits r e
  writer : Fits full e
  wrote : ∃ s, Seeded false e le 0 (empty 4) (sourceBlock e) s b ∧ pack s = source
  populated : Image e le initial b
  selected : TypedSortResize.Selected e r b .oddFirst
  validated : validate r e b = .normal (r.record e b)
  length : (r.record e b).length = some 4
  gathered : TypedSortResize.Reads r initial e le b 0 source

theorem beginLoop (track : Bool) (e : Element) (le : Bool) :
    ∃ b, Began (target track) e le b := by
  have seeded : ∃ s, TypedSortResize.populate false (empty 4) = some s ∧ pack s = source :=
    ⟨_,rfl,rfl⟩
  obtain ⟨s,done,packed⟩ := seeded
  obtain ⟨b,wrote,post⟩ := TypedSortResize.populated
    (IteratorStable.empty_image e le (show 4 ≤ 8 by decide)) done
  have image := transfer post
  rw [packed] at image
  have image' : Image e le initial b := image
  have length : (target track).length initial.size = some 4 := by cases track <;> rfl
  obtain ⟨valid,len⟩ := TypedRABBatch.validated image' length
  have fits : (target track).endPos ≤ 4 := by cases track <;> decide
  refine ⟨b,IteratorResize.construct fits e,
    IteratorResize.construct (show full.endPos ≤ 4 by decide) e,⟨s,wrote,packed⟩,image',
    TypedSortResize.selected ..,valid,len,?_⟩
  have gathered := TypedSortResize.read image'
    (show 0+4 ≤ cells (target track) initial by rw [cells,length];exact Nat.le_refl _)
  cases track <;> exact gathered

def Assertions (track : Bool) (row : Row) (e : Element) (le : Bool) :=
  ∀ b, Image e le (initial.after row.count) b →
  ∀ ys, Compatible row.count (format e).big ys →
    ∃ t d, Returned (target track) e le (initial.after row.count) b ys t d ∧
      Examined e le d row.post

def Run (track : Bool) (row : Row) (e : Element) (le : Bool) :=
  ∃ b, Began (target track) e le b ∧
    (∀ d, Steps e row.count b [] d → ¬ Image e le (initial.after row.count) d) ∧
    ∀ qs, Queries (format e).big qs → qs ≠ [] →
      ∃ c, Steps e row.count b qs c ∧ Image e le (initial.after row.count) c ∧
        ∀ ys, Compatible row.count (format e).big ys →
          ∃ t d, Returned (target track) e le (initial.after row.count) c ys t d ∧
            Examined e le d row.post

theorem execute {track : Bool} {row : Row} {e : Element} {le : Bool}
    (bound : row.count ≤ 8) (change : row.count ≠ 4) (ok : Assertions track row e le) :
    Run track row e le := by
  obtain ⟨b,prepared⟩ := beginLoop track e le
  refine ⟨b,prepared,fun _ empty => no_resize prepared.populated empty change,?_⟩
  intro qs admissible nonempty
  obtain ⟨c,trace,post⟩ := steps prepared.populated bound admissible nonempty
  exact ⟨c,trace,post,ok c post⟩
end JsProof.Test262.TypedSortAdjust

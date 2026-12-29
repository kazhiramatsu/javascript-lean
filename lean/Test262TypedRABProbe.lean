import Test262TypedRABProbeBranch

/-!
Exact scope of the direct calls. The conversions are sequenced only
after validation. Both internal lengths use the original live extent.
The second call sees the new byte length on every indexed Get or
HasProperty even when the fixed-length view has become invalid.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABProbe
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayResize (format)
open Resizable (Block)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorResizeCallback (State Memory emitted concrete)
open IteratorSearch (Case Edit Assertion entry start update argument)
open ArraySearch (Method Trail)
open KeyedTable.Read (take word datum Reader number)
open IteratorResize.Read (nat name)
open TypedArrays.Search (Input Backing Invoked Matched)

open TypedRABCallback (validated)

structure Checked (c : Case) (le : Bool) (e : Element) (before after : Block) : Prop where
  ready : IteratorSearch.Ready c
  allocated : (c.region.view e).offset % e.bytes = 0 ∧
    (c.region.view e).Fits (c.size*e.bytes)
  helper : ∀ derived n, IteratorLocate.helper e derived n = some (emitted (format e).big n)
  initialized : IteratorStable.Changed e le (IteratorStable.empty c.size)
    (extent e c.size DataViews.zeros) (.fill c.write) before
  content : Image e le c.buffer before
  accepted : validated (c.region.record e before) = .normal (c.region.record e before)
  captured : (c.region.record e before).length = some c.size
  first : Answer c e le before after false
  converted : Conversion.Exotic.Converts c.change.methods Symbols.Constant.toPrimitive.id start
    (some .number) (.object argument) (.normal (.primitive (.number c.change.value)),update start)
  resized : Resizable.Resize 0 before (c.change.size*e.bytes) true (true,after)
  retained : Image e le (c.buffer.after c.change.size) after
  last : Answer c e le before after true

theorem checked {c : Case} (ok : c.check = true) (le : Bool) (e : Element) :
    ∃ before after, Checked c le e before after := by
  obtain ⟨before,after,l,r,p⟩ := IteratorSearch.complete ok le e
  have size := length_eq p
  exact ⟨before,after,p.bounds,p.alignment,p.helper,p.initialized,p.content,
    TypedSpeciesDefault.valid_result size,size,answer p p.first,IteratorSearch.valueOf c.change,
    p.resized,p.retained,answer p p.last⟩

def verify := IteratorSearch.verify

structure Passed (xs : List Case) : Prop where
  present : xs ≠ []
  roster : ∀ c, c ∈ xs → ∀ le enabled, TypedArrayFamily.Visits
    (fun e => ∃ before after, Checked c le e before after) (ForOf.Resize.constructors enabled)

theorem sound {xs : List Case} (ok : verify xs = true) : Passed xs := by
  rw [verify,IteratorSearch.verify,Bool.and_eq_true,Bool.not_eq_true',Values.checked_all] at ok
  refine ⟨fun empty => ?_,fun c member le enabled => TypedArrayFamily.visits_iff.mpr ?_⟩
  · rw [empty] at ok
    cases ok.1
  · intro e _
    exact checked (ok.2 c member) le e

namespace Staged
open IteratorFragments (Spells Chunk)

structure Certificate (s : String) where
  tree : Chunk read true s
  cases : List Case
  exactList : tree.items = cases
  tested : cases.all Case.check = true

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ pre source cases, effective = script strict (pre ++ source) ∧
    headerOK pre = true ∧ Spells read true cases source ∧ Passed cases

theorem passBoth {src pre source : String} (cert : Certificate source)
    (bind : src = pre ++ source) (comment : headerOK pre = true)
    (mode : Bool) : Pass mode (script mode src) := by
  have links := cert.tree.source
  rw [cert.exactList] at links
  have live : (!cert.cases.isEmpty) = true := by
    cases eq : cert.cases with
    | nil => exact (links.nonempty eq).elim
    | cons => rfl
  exact ⟨pre,source,_,congrArg (script mode) bind,comment,links,
    sound (Bool.and_eq_true_iff.mpr ⟨live,cert.tested⟩)⟩

end Staged
end JsProof.Test262.TypedRABProbe

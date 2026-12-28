import Test262IteratorSearchWindow
import ObjectArraySearchSnapshot

/-!
For every possible probe, choose a fresh witness at the time of
the probe. Its length can differ from the search window length.
An invalid key is skipped by indexOf and lastIndexOf. Includes
reads undefined in the same situation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorSearch
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorResizeCallback (State Memory Plan initial emitted cells concrete)
open IteratorStable (Rule Write Mutation)
open ArraySearch (Method Request Query Searches Visits Trail)
open KeyedTable.Read (take text word datum Reader Atom number)
open IteratorResize.Read (nat name width)
open Assign (lengthKey indexKey)

def observe (c : Case) (e : Element) (le : Bool) (last : Bool) (b : Block) (k : Nat) :=
  IteratorLocate.slot (c.assertion last).method (concrete c.region e le b k)

variable {c : Case} {e : Element} {le last : Bool} {b : Block} {k : Nat}

theorem reads_cell (h : Memory) (image : Image e le (c.plan.atState h.extra) b)
    (small : k < Arrays.maxLength) :
    let op := c.ops (format e).big
    let cell := concrete c.region e le b k
    op.get h owner (indexKey k) = some (.normal (cell.getD .undef),h) ∧
      op.has h owner (indexKey k) = some (.normal cell.isSome,h) := by
  rw [IteratorResizeCallback.projected image]
  exact ⟨IteratorResizeCallback.get_key (p:=c.plan) (big:=(format e).big) (h:=h) small,
    IteratorResizeCallback.has_key (p:=c.plan) (big:=(format e).big) (h:=h) small⟩

theorem exact_probe (m : Method) (h : Memory) (image : Image e le (c.plan.atState h.extra) b)
    (small : k < Arrays.maxLength) :
    ArraySearch.probe (c.ops (format e).big) m h owner k =
      some (.normal (IteratorLocate.slot m (concrete c.region e le b k)),h) := by
  obtain ⟨get,has⟩ := reads_cell (c:=c) h image small
  exact IteratorLocate.combine m get has

theorem snapshot (ok : Ready c)
    (image : Image e le (c.plan.atState (entry last).extra) b) :
    ArraySearch.Snapshot (c.selection (format e).big last) (entry last) (observe c e le last b) := by
  intro j valid
  have inside := ArraySearch.Window.within valid
  rw [captured] at inside
  have limit : c.size ≤ Arrays.maxLength := Nat.le_trans ok.small (by decide)
  exact exact_probe (c:=c) (c.assertion last).method _ image (Nat.lt_of_lt_of_le inside limit)

theorem invalid_key (image : Image e le (c.plan.atState (entry last).extra) b)
    (gone : ¬ k < cells c.region (c.plan.atState (entry last).extra)) :
    let cell := concrete c.region e le b k
    IteratorLocate.slot .includes cell = some .undef ∧
    IteratorLocate.slot .indexOf cell = none ∧
    IteratorLocate.slot .lastIndexOf cell = none := by
  rw [IteratorResizeCallback.projected image,IteratorResizeCallback.atIndex,ite_eq_right gone]
  exact ⟨rfl,rfl,rfl⟩

theorem invalid_can_match :
    ArraySearch.decideStep .includes .undef k (.normal (IteratorLocate.slot .includes none)) =
      some (.normal (some k)) ∧
    ArraySearch.decideStep .indexOf .undef k (.normal (IteratorLocate.slot .indexOf none)) = none ∧
    ArraySearch.decideStep .lastIndexOf .undef k (.normal (IteratorLocate.slot .lastIndexOf none)) = none :=
  ⟨rfl,rfl,rfl⟩
end JsProof.Test262.IteratorSearch

import Test262ArraySortAdjustRead
import Test262ArraySortBorrow
import Test262TypedSortAdjust

/-!
Use the *borrowed* Array sort entry and visit proof. Since every
initial index exists, the same captured values feed the resizing
comparison body and all puts. The original item count equals the
captured length even after shrinkage, so there is no deletion phase.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySortAdjust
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
open TypedSortAdjust (source initial target Row Examined Queries Compatible Steps
  Fits sourceBlock Returned grade)
open ArraySortBorrow (Captured)
open TypedSortAdjust (predicted)
open TypedSortResize (Seeded)
open IteratorStable (empty)
open TypedArrayFamily (Visits)

def noDeletes (big : Bool) (ys : Packet) :=
  ArraySort.script (ArraySortBorrow.plan source.length (TypedArrays.NatSort.key grade))
      (ys.map (scalar big)) =
    ArraySort.puts owner 0 (ys.map (scalar big))

theorem sameCount {big : Bool} {ys : Packet} (perm : ys.Perm source) :
    noDeletes big ys := by
  have length : (ys.map (scalar big)).length = source.length := by
    rw [List.length_map,perm.length_eq]
  change ArraySort.puts _ _ _ ++ ArraySort.deletions owner (ys.map (scalar big)).length
      (source.length - (ys.map (scalar big)).length) = _
  rw [length,Nat.sub_self]
  exact List.append_nil _

structure Started (track : Bool) (e : Element) (le : Bool) (b : Block) : Prop where
  view : Fits (target track) e
  writer : Fits full e
  wrote : ∃ s, Seeded false e le 0 (empty 4) (sourceBlock e) s b ∧ pack s = source
  read : Captured (target track) e le initial b true (TypedArrays.NatSort.key grade) source

def Run (track : Bool) (row : Row) (e : Element) (le : Bool) :=
  ∃ b, Started track e le b ∧
    (∀ d, Steps e row.count b [] d → ¬ Image e le (initial.after row.count) d) ∧
    ∀ qs, Queries (format e).big qs → qs ≠ [] →
      ∃ c, Steps e row.count b qs c ∧ Image e le (initial.after row.count) c ∧
        ∀ ys, Compatible row.count (format e).big ys →
          noDeletes (format e).big ys ∧
          ∃ t d, Returned (target track) e le (initial.after row.count) c ys t d ∧
            Examined e le d row.post

theorem run {r : Row} {track : Bool} (ok : predicted track r.count = some r.post)
    (e : Element) (le : Bool) : Run track r e le := by
  obtain ⟨b,start,silent,post⟩ := TypedSortAdjust.checkLoop ok e le
  have capture := ArraySortBorrow.captured start.populated (target track) true
    (TypedArrays.NatSort.key grade)
  have dense : ArraySortBorrow.list (target track) initial = source := by cases track <;> rfl
  rw [dense] at capture
  refine ⟨b,⟨start.target,start.writer,start.wrote,capture⟩,silent,?_⟩
  intro qs allowed seen
  obtain ⟨c,done,stored,results⟩ := post qs allowed seen
  exact ⟨c,done,stored,fun ys how => ⟨sameCount how.1,results ys how⟩⟩

def verify := TypedSortAdjust.verify

structure Diagnostic (p : Program) : Prop where
  sameSize : p.fixed.count = p.tracking.count
  possible : ∀ big, ∃ qs ys, Queries big qs ∧ qs ≠ [] ∧ Compatible p.fixed.count big ys
  fixed : ∀ le enabled, Visits (fun e => Run false p.fixed e le)
    (ForOf.Resize.constructors enabled)
  tracking : ∀ le enabled, Visits (fun e => Run true p.tracking e le)
    (ForOf.Resize.constructors enabled)

theorem verified {p : Program} (ok : verify p = true) : Diagnostic p := by
  obtain ⟨same,fixed,tracking⟩ := of_decide_eq_true ok
  refine ⟨same,?_,fun le _ => TypedArrayFamily.visits_iff.mpr (fun e _ => run fixed e le),
    fun le _ => TypedArrayFamily.visits_iff.mpr (fun e _ => run tracking e le)⟩
  intro big
  obtain ⟨qs,ok,nonempty⟩ := TypedSortAdjust.possible big
  exact ⟨qs,TypedSortAdjust.rising,ok,nonempty,TypedSortAdjust.compatible _ _⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Diagnostic p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.ArraySortAdjust

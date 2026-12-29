import Test262TypedRABBackwardFill

/-!
Backwards search after shrinking. The original length determines
negative starting positions, including a start before zero, while
HasProperty consults the shrunken buffer. The internal projection used
for indexed read lemmas changes only the unused maximum field. Actual
resize operations retain the maximum in the input script.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABBackward
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness SetRead)
open DataViews (Bytes zeros)
open TypedArrayResize (format)
open Resizable (Block Resize resized)
open IteratorResize (Buffer Region Image owner extent span)
open IteratorResizeCallback (State Memory emitted concrete atIndex)
open IteratorSearch (Edit start update argument)
open ArraySearch (Method Trail)
open KeyedTable.Read (take word datum Reader number)
open IteratorResize.Read (nat)
open TypedArrays.Search (Input Backing Invoked Matched)
open TypedArrayFamily (Family)
open ForOf.Resize (scalar conversion load)

open TypedRABProbe (convert coerced select dispatch dispatched)
open TypedRABCallback (validated)
open IteratorLocate (access)

def Program.window (p : Program) (r : Row) :=
  ArraySearch.window .lastIndexOf p.size (some (ArraySearch.truncate r.position))

def Program.read (p : Program) := atIndex false view p.storage

def Program.check (p : Program) (r : Row) :=
  decide (ArraySearch.answer .lastIndexOf
    (TypedArrays.Search.result .lastIndexOf p.needle p.read (p.window r))
    = .primitive (.number r.expected))

def Program.input (p : Program) (e : Element) (le : Bool) (b t : Block) (r : Row) :
    Input Memory :=
  ⟨.lastIndexOf,p.needle,fun h => (view.record e (select h b t)).length,
    convert (p.edit r),fun h => concrete view e le (select h b t)⟩

def Program.backing (p : Program) : Backing Memory State :=
  ⟨fun h => IteratorLocate.ops view (if h.extra.resized then p.storage else
      ⟨p.size,fun _ => p.value⟩) false,id,owner⟩

variable {p : Program} {e : Element} {le : Bool} {b t u : Block} {r : Row}

theorem captured (filled : Filled p e le b t) :
    (view.record e t).length = some p.size := by
  have hsize : t.size = p.size * e.bytes := congrArg Block.size filled.layout
  rw [Region.record,hsize]
  have length := TypedArrays.tracking_length (i:=owner) (v:=view.view e)
    (n:=p.size*e.bytes) rfl (by change 0*e.bytes ≤ _; rw [Nat.zero_mul]; exact Nat.zero_le _)
  change _ = some ((p.size*e.bytes-0*e.bytes)/e.bytes) at length
  rw [Nat.zero_mul,Nat.sub_zero,Nat.mul_div_cancel _ e.positive] at length
  exact length

theorem retained (filled : Filled p e le b t) (small : p.size ≤ 8)
    (down : p.next ≤ p.size) (shrink : Resize 0 t (p.next*e.bytes) true (true,u)) :
    Image e le p.storage {u with maximum:=8*e.bytes} := by
  refine ⟨Nat.le_trans down small,shrink.copied.2.2.1,rfl,?_⟩
  intro i hit
  have post := Nat.mul_le_mul_right e.bytes (show i+1 ≤ p.next from hit)
  have pre := Nat.mul_le_mul_right e.bytes (Nat.le_trans (show i+1 ≤ p.next from hit) down)
  have hsize : t.size = p.size * e.bytes := congrArg Block.size filled.layout
  rw [← hsize] at pre
  have same := ForOf.Resize.sameBytes (little:=le) pre post shrink
  have value := same.trans (filled.values _ (Nat.lt_of_lt_of_le hit down))
  change load e le i u = .primitive (scalar e p.value)
  rw [scalar,filled.converted.1]
  exact value

theorem searched (filled : Filled p e le b t) (live : 0 < p.size) (small : p.size ≤ 8)
    (down : p.next ≤ p.size) (shrink : Resize 0 t (p.next*e.bytes) true (true,u))
    (ok : p.check r = true) :
    Invoked p.backing (p.input e le t u r) start
      (.normal (.primitive (.number r.expected)),update start) := by
  let h := update start
  let arg := p.input e le t u r
  let q := p.backing.query arg h (p.window r)
  let z := retained filled small down shrink
  have numeric := filled.converted.1
  have stable : TypedArrays.Search.SnapshotOf q h p.read := by
    intro j bound
    have length : (p.window r).length = p.size := ArraySearch.window_length ..
    have inside := ArraySearch.Window.within (show j < (p.window r).count from bound)
    rw [length] at inside
    have limit := Nat.lt_of_lt_of_le inside (Nat.le_trans small (by decide : 8 ≤ Arrays.maxLength))
    have observed := (access view z).search h .lastIndexOf _ limit
    rw [IteratorResizeCallback.projected z,TypedRABLocate.matching,numeric] at observed
    exact observed
  have proven : Matched q h (arg.read h)
      (TypedArrays.Search.result .lastIndexOf p.needle p.read (p.window r)) := by
    refine ⟨?_,(TypedArrays.Search.matched stable).trace⟩
    intro j bound
    have got := stable j bound
    have eq : arg.read h (q.window.index j) = p.read (q.window.index j) := by
      have spot := IteratorResizeCallback.projected (r:=view) z (q.window.index j)
      rw [numeric] at spot
      exact spot
    unfold TypedArrays.Search.observe
    rw [eq]
    exact got
  obtain ⟨k,eq⟩ : ∃ k, p.size = k+1 := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt live)
  have answer := of_decide_eq_true ok
  rw [← answer]
  have size : arg.length start = some (k+1) := (captured filled).trans (congrArg some eq)
  refine Invoked.searched size (coerced (p.edit r)) ?_
  rw [← eq]
  exact proven
end JsProof.Test262.TypedRABBackward

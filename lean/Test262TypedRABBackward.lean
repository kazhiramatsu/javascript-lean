import Test262TypedRABBackwardSearch
import ObjectTypedRegionLaws
import Test262TypedGetterObserve

/-!
One mutable resizable block per numeric constructor. The next grow
starts with the exact bytes left by the previous search. A new index
object is private to each iteration and does not escape the call.
No step can return a matching cell from the discarded suffix.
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

open TypedRABProbe (dispatch dispatched)
open TypedRABCallback (validated)
open TypedArrays.Region (Constructed)

def verify (p : Program) : Bool :=
  decide (0 < p.size ∧ p.size ≤ 8 ∧ p.next ≤ p.size) && admissible p.value &&
    !p.rows.isEmpty && p.rows.all p.check

def Program.zero (p : Program) (e : Element) : Block := ⟨0,p.size*e.bytes,zeros⟩

def openView (e : Element) : TypedArrays.Region.Input Unit :=
  ⟨e,0,false,fun h => (.ok 0,h),none,fun _ => .live 0⟩

structure Step (p : Program) (e : Element) (le : Bool) (b : Block) (r : Row) (t full middle : Block) : Prop where
  grow : Resize 0 b (p.size*e.bytes) true (true,full)
  stores : Filled p e le full middle
  method : dispatch .lastIndexOf view e middle
  accepted : validated (view.record e middle) = .normal (view.record e middle)
  length : (view.record e middle).length = some p.size
  conversion : Conversion.Exotic.Converts (p.edit r).methods Symbols.Constant.toPrimitive.id start
    (some .number) (.object argument) (.normal (.primitive (.number r.position)),update start)
  shrink : Resize 0 middle (p.next*e.bytes) true (true,t)
  result : Invoked p.backing (p.input e le middle t r) start
    (.normal (.primitive (.number r.expected)),update start)

inductive Steps (p : Program) (e : Element) (le : Bool) : Block → List Row → Prop
  | done : Steps p e le b []
  | cons {full middle : Block} : Step p e le b r t full middle → Steps p e le t rest → Steps p e le b (r::rest)

structure Complete (p : Program) (le : Bool) (e : Element) : Prop where
  width : TypedGetter.Width e
  view : Constructed (openView e) owner ()
    (.ok (TypedRABBackward.view.record e (p.zero e)),())
  initialization : (p.zero e).size = 0
  observed : Steps p e le (p.zero e) p.rows

def Passed (p : Program) :=
  ∀ flags : TypedArrayFamily.Features, ∀ enabled le, flags.direct = [.passthrough] ∧
    TypedArrayFamily.Visits (Complete p le) (Family.numeric.elements enabled)

variable {p : Program} {e : Element} {b : Block} {rs : List Row}

theorem sequence (live : 0 < p.size) (small : p.size ≤ 8) (down : p.next ≤ p.size)
    (literal : admissible p.value = true) (member : Family.numeric.contains e = true)
    (ok : rs.all p.check = true) (le : Bool) (capacity : b.maximum = p.size*e.bytes) :
    Steps p e le b rs := by
  induction rs generalizing b with
  | nil => exact .done
  | cons r rest ih =>
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
    have reach : p.size*e.bytes ≤ b.maximum := Nat.le_of_eq capacity.symm
    have grow := Resize.transferred (id:=0) reach
    obtain ⟨middle,writes⟩ := filled (p:=p) le _ member literal grow.copied.2.2.1
    have max : middle.maximum = p.size*e.bytes := congrArg Block.maximum writes.layout
    have shrink := Resize.transferred (id:=0) (Nat.le_trans (Nat.mul_le_mul_right e.bytes down)
      (Nat.le_of_eq max.symm))
    have length := captured writes
    exact .cons ⟨grow,writes,dispatched ..,TypedSpeciesDefault.valid_result length,
      length,IteratorSearch.valueOf _,shrink,searched writes live small down shrink first⟩
      (ih last max)

theorem verified (ok : verify p = true) : Passed p := by
  obtain ⟨a,tested⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨b,_⟩ := Bool.and_eq_true_iff.mp a
  obtain ⟨limits,literal⟩ := Bool.and_eq_true_iff.mp b
  obtain ⟨live,small,down⟩ := of_decide_eq_true limits
  intro flags enabled le
  refine ⟨flags.only_passthrough,TypedArrayFamily.visits_iff.mpr ?_⟩
  intro e hit
  have numeric := ((Family.admitted ..).mp hit).1
  refine ⟨TypedGetter.width e,?_,rfl,sequence live small down literal numeric tested le rfl⟩
  have eq : 0*e.bytes = 0 := Nat.zero_mul _
  unfold view Region.record Region.view
  rw [eq]
  exact .aligned (start:=0) rfl (Nat.zero_mod _) (.omitted rfl
    (.success rfl (.auto rfl (Nat.zero_le _))))

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedRABBackward

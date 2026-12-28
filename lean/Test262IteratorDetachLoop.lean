import Test262IteratorDetachRead

/-!
For a positive initial length, one body execution is forced. The
host detaches exactly the receiver's buffer, the counter is incremented
once and the next request throws. This includes one-element views,
where an exhaustion check before the fresh witness would be wrong.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorDetach
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Capacity Witness)
open TypedArrayFamily (Family Factory Features Visits visits_iff)
open TypedArrayStates (Layout targetId target bufferId)
open TypedArraySetup (Request Built Detached factories tracks)
open KeyedTable.Read (take number datum)

open TypedArrayBrands (Entry resolve)
open TypedArrayFamily (projection address)
open TypedArrayStates (inherited_method)

def keyMethod : Entry := ⟨17,.prototype,"keys",0,.validate⟩

def ReadsKeys (k : Element) : Prop :=
  let h := projection k .prototype (.named "keys")
  ∀ callbacks : Calls Unit, Get callbacks h (address .prototype k)
    (TypedArrayProperties.propertyKey (.named "keys")) target 2
      (.normal (.object keyMethod.id),h)

theorem lookup (l : Layout) (cap : Capacity) : ReadsKeys l.kind ∧
    TypedArrayBrands.call (l.store cap) (.object keyMethod.id) target [] =
      TypedArrayBrands.enter (l.store cap) target [] .validate :=
  inherited_method (show resolve .prototype "keys" = some keyMethod from rfl) l cap []

def before (p : Program) (k : Element) (f : Factory) : Witness :=
  (p.request.layout k f).record (.live (p.request.capacity k))

def after (p : Program) (k : Element) (f : Factory) : Witness :=
  (p.request.layout k f).record .detached

variable {p : Program} {k : Element} {f : Factory} {flags : Features}

theorem size (ok : p.request.ok k = true) (f : Factory) :
    (before p k f).length = some p.count := by
  rw [before,Layout.record,TypedArrays.live_length (TypedArraySetup.in_bounds ok f)]
  change some ((if tracks f then none else some p.count).getD
    ((p.count*k.bytes - 0) / k.bytes)) = _
  rw [Nat.sub_zero,Nat.mul_div_cancel _ k.positive]
  cases tracks f <;> rfl

abbrev Counter := Number

def increment (x : Counter) := Compound.ArithmeticNumber.sum x (.ofNat 1)

structure Loop (p : Program) (z : Counter) (f : Factory) (k : Element) : Prop where
  construction : Built p.request k f
  keys : ReadsKeys k
  count : (before p k f).length = some p.count
  once : ∀ (h : Heap Unit) (proto : Indexed.Layout) (cells later : Indexed.Cells),
    let initial := Indexed.start h targetId .key
    ∃ out,
      Indexed.viewNext proto (before p k f) cells initial = some (.normal out) ∧
      IteratorResult.Created h proto.object (Indexed.number 0) false out.1 out.2.heap ∧
      out.2.cursor.source = some targetId ∧ out.2.cursor.index = 1 ∧
      Detached (p.request.layout k f) (p.request.capacity k) ∧
      increment p.initial = some z ∧
      Indexed.viewNext proto (after p k f) later out.2 = some .typeError

theorem run_loop {z : Counter} (positive : 0 < p.count) (small : p.count ≤ 4096)
    (sum : increment p.initial = some z) (mem : f ∈ factories .mutable flags) (k : Element) :
    Loop p z f k := by
  have ok : p.request.ok k = true := by
    change (decide (p.count ≤ 4096) && true) = true
    rw [decide_eq_true small]; rfl
  have length := size ok f
  have bound := Nat.le_trans small (show 4096 ≤ ArraySearch.limit from by decide)
  refine ⟨TypedArraySetup.built ok mem,(lookup (p.request.layout k f) (.live (p.request.capacity k))).1,
    length,?_⟩
  intro h proto cells later init
  obtain ⟨first,made,src,i⟩ := Indexed.view_first_key h proto cells length positive bound
  exact ⟨_,first,made,src,i,TypedArraySetup.detach _ _,sum,
    Indexed.view_after_detach (wt:=before p k f) src proto later⟩
end JsProof.Test262.IteratorDetach

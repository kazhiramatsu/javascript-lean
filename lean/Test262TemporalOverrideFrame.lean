import Test262TemporalOverrideStore

/-!
Make the effect of an ordinary Get observable before proving that
SystemDateTime does not perform it. Use both the array lengths and
their own zero slots, as well as the independent invocation trace.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalOverride
open Objects Objects.Temporal
open Values (Text)
open GeneratorMeta (V key str ascii)
open TemporalNow.Fixture (prop)

def readEffect (p : Program) := ((record installed.heap p.onRead).allocate {}).2
def callEffect (p : Program) := record (readEffect p) p.onCall

theorem throughProperty (p : Program) :
    Get (hooks p) installed.heap 9 name (.object 9) 1 (.normal (.object 16),readEffect p) ∧
    hooks p 16 (.object 9) [] (readEffect p) = (.normal .undef,callEffect p) ∧
    (readEffect p).extra = [p.onRead] ∧ (callEffect p).extra = [p.onRead,p.onCall] ∧
    (callEffect p).node 12 = some (Arrays.build (some 11) 2
      [some (.primitive (.text p.onRead)),some (.primitive (.text p.onCall))]) :=
  ⟨get_iff.mpr rfl,rfl,rfl,rfl,rfl⟩

theorem live : TemporalNow.Live TemporalNow.Fixture.realm .plainTime installed :=
  ⟨⟨_,rfl,rfl⟩,⟨_,rfl,rfl⟩,⟨_,rfl,rfl⟩,⟨_,rfl,rfl⟩,⟨_,rfl,rfl⟩,
    ⟨_,rfl⟩,⟨_,rfl,rfl⟩,⟨_,rfl,rfl⟩,by intro f h;cases f <;> cases h⟩

def Empty (t : World Trace) (i : ObjectId) :=
  t.heap.node i = some emptyArray ∧
  IntrinsicOwn.Reads t.heap i Assign.lengthKey (.primitive (.number (.ofNat 0))) ∧
  IntrinsicOwn.Present t.heap i (Assign.indexKey 0) false

theorem empty {t : World Trace} {i : ObjectId} (node : t.heap.node i = some emptyArray) :
    Empty t i :=
  ⟨node,IntrinsicOwn.reads (w := true) (e := false) (c := false) node rfl,_,node,rfl⟩

def Unread (t : World Trace) :=
  t.heap.node 9 = some shadow ∧ t.heap.extra = [] ∧ Empty t 12 ∧ Empty t 13

theorem unchanged {t : World Trace} (ext : installed.extendsHeap t) : Unread t :=
  ⟨(ext.2 _ _ rfl).1,ext.1,empty (ext.2 _ _ rfl).1,empty (ext.2 _ _ rfl).1⟩

end JsProof.Test262.TemporalOverride

import Test262RegExpLegacyRealm
import ObjectRegExpLegacyAccessCompile
import ObjectRegExpRecompileData
import Test262RegExpRecompileSyntax

/-! Two projected intrinsic environments. The method's realm selects
the TypeError constructor. The newTarget chooses the instance prototype
and legacy bit. Both empty-pattern initializations use the same ordinary
lastIndex write and the shared RegExp language classifier. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpLegacyCompile
open Objects
open Values (Text Number)
open Objects.RegExpLegacyAccess
open RegExpLegacyRealm
open Objects.RegExpRecompile (reset reset_write positiveZero Finished)
open Objects.RegExpExec (lastKey)
open PrimitiveHome (key)

abbrev Memory := Objects.RegExpRecompile.Memory RegExpCell.Rule (State Unit)
abbrev Runtime := Objects.RegExpRecompile.Runtime RegExpCell.Rule (State Unit)
abbrev V := Objects.Value

def convert : Convert Unit := fun h _ => (.typeError,h)
def runtime : Runtime :=
  ⟨Test262.RegExpRecompile.runtime.classify,fun _ _ => none,call 0 convert⟩
def emptyRule := (Test262.RegExpRecompile.derive [] []).get (by rfl)
def empty : Objects.RegExpRecompile.Slots RegExpCell.Rule := ⟨[],[],emptyRule⟩

theorem valid : runtime.classify [] [] = some (.valid emptyRule) := rfl

def homeProto : Object :=
  (bare 2).put (key "compile") (.data (.object 8) true false true)
def awayProto : Object :=
  (bare 6).put (key "compile") (.data (.object 11) true false true)

def realm : World Unit :=
  let h := (fresh.setNode 3 homeProto).setNode 7 awayProto
  let h := (h.setNode 8 (bare 1)).setNode 11 (bare 5)
  (h.setNode 12 (bare 1)).setNode 13 (bare 5)

def parents := (realm.allocate child).2
def subclassHeap := (parents.allocate members).2

theorem heritage_step :
    ClassDefinition.Selected (heritage convert) realm (.object 0) (.normal ⟨0,some 3⟩,realm) ∧
    realm.node childId = none ∧ subclassHeap.node childId = some child ∧
    subclassHeap.node (childId+1) = some members :=
  ⟨ClassDefinition.select_iff.mp rfl,rfl,rfl,rfl⟩

structure Image where
  m : Memory
  brands : Brands

def initialImage (h : World Unit) : Image := ⟨⟨h,fun _ => none⟩,fun _ => none⟩

def raw (p : Nat) := (bare p).put lastKey (.data .undef true false false)
def Image.next (x : Image) := x.m.heap.nodes.length
def Image.allocated (x : Image) (p : Nat) : Memory :=
  {x.m with heap := (x.m.heap.allocate (raw p)).2}

def create (x : Image) (source owner target p : Nat) : Image :=
  let m := x.allocated p
  let i := x.next
  ⟨m.install i empty (m.heap.setNode i (reset (raw p))),
   fun j => if i = j then some (allocate source owner target) else x.brands j⟩

structure Created (x y : Image) (source owner target p : Nat) : Prop where
  read : Get runtime.call x.m.heap target prototype (.object target) 1
    (.normal (.object p),x.m.heap)
  fresh : x.m.heap.node x.next = none
  allocated : x.m.heap.allocate (raw p) = (x.next,(x.allocated p).heap)
  initialized : Finished runtime (x.allocated p) x.next [] [] (.returned x.next,y.m)
  slots : y.m.slots x.next = some empty
  brand : y.brands x.next = some (allocate source owner target)
  object : y.m.heap.node x.next = some (reset (raw p))

theorem created {x source owner target p}
    (got : Get runtime.call x.m.heap target prototype (.object target) 1
      (.normal (.object p),x.m.heap)) :
    Created x (create x source owner target p) source owner target p := by
  have hit : (x.allocated p).heap.node x.next = some (raw p) :=
    Heap.node_allocate _ _
  have assigned := reset_write runtime.call hit
    (show (raw p).own lastKey = some (.data .undef true false false) from rfl)
  exact ⟨got,x.m.heap.allocate_fresh (raw p),rfl,.valid valid ⟨_,_,assigned,rfl⟩,
    Objects.RegExpRecompile.here _ _ _ _,ite_eq_left rfl,Heap.node_setNode hit _⟩

def root := initialImage realm
def one := create root 0 0 0 3
def two := create one 1 4 4 7
def parent := initialImage subclassHeap
def derived := create parent 0 0 childId (childId+1)

theorem new_local : Created root one 0 0 0 3 := created (get_iff.mpr rfl)
theorem new_foreign : Created one two 1 4 4 7 := created (get_iff.mpr rfl)
theorem new_derived : Created parent derived 0 0 childId (childId+1) := created (get_iff.mpr rfl)

end JsProof.Test262.RegExpLegacyCompile

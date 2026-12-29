import Test262DateInstance
import ObjectTag
import ObjectLineage

/-!
One Date constructor and prototype for every row, with a separate
intrinsic Object.prototype.toString. Date instances carry an internal
epoch and are fresh non-callable ordinary objects. An optional write
to Date.prototype.toString installs the actual Object method.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateAppearance
open Objects Objects.Dates
open GeneratorMeta (V key str)
open IntrinsicOwn (Reads)
open DateRealm (Created Holds)

def callable (i : ObjectId) := decide (i < 11) && i != 1 && i != 5 && i != 9

def realm : DateRealm.Realm := ⟨0,1,2,3,4,9,10,5,11,callable⟩

def method (n : String) (i : ObjectId) : Key × Descriptor :=
  (key n,.data (.object i) true false true)

def ctor (p : ObjectId) : Object :=
  {prototype := some 3,properties := [(key "prototype",.data (.object p) false false false)]}

def base (swapped : Bool) : Object :=
  {prototype := some 5, properties :=
    [method "constructor" 0,method "toString" (if swapped then 8 else 2)]}

def root : Object := {properties := [method "toString" 8,method "isPrototypeOf" 6]}
def fn : Object := {prototype := some 3}
def functionRoot : Object := {prototype := some 5,properties := [method "call" 4]}

def initial (swapped : Bool) (s : S) : World S :=
  ⟨⟨[ctor 1,base swapped,fn,functionRoot,fn,root,fn,ctor 5,fn,{},fn,{}],s⟩,fun _ => none⟩

structure Ready (swapped : Bool) (w : World S) : Prop where
  date : w.heap.node 0 = some (ctor 1)
  proto : w.heap.node 1 = some (base swapped)
  func : w.heap.node 3 = some functionRoot
  obj : w.heap.node 5 = some root
  constructorObject : w.heap.node 7 = some (ctor 5)
  text : w.heap.node 8 = some fn
  last : w.heap.node 11 = some {}

theorem ready (swapped : Bool) (s : S) : Ready swapped (initial swapped s) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

variable {S : Type} {w t : World S} {swapped : Bool} {i : ObjectId} {e : Epoch}

theorem Ready.keep (pre : Ready swapped w) (ext : w.extendsHeap t) : Ready swapped t :=
  ⟨(ext.2 _ _ pre.date).1,(ext.2 _ _ pre.proto).1,(ext.2 _ _ pre.func).1,
    (ext.2 _ _ pre.obj).1,(ext.2 _ _ pre.constructorObject).1,
    (ext.2 _ _ pre.text).1,(ext.2 _ _ pre.last).1⟩

def Replaced (s : S) :=
  let h := (initial false s).heap
  Reads h 0 (key "prototype") (.object 1) ∧
  Reads h 7 (key "prototype") (.object 5) ∧ Reads h 5 (key "toString") (.object 8) ∧
  ∀ c, Set c h 1 (key "toString") (.object 8) (.object 1) 1
    (.normal true,(initial true s).heap)

theorem replaced (s : S) : Replaced s := by
  refine ⟨fun c => get_iff.mpr rfl,fun c => get_iff.mpr rfl,fun c => get_iff.mpr rfl,?_⟩
  intro c
  exact set_iff.mpr rfl

theorem Ready.prototype (pre : Ready swapped w) :
    Reads w.heap 0 (key "prototype") (.object 1) :=
  fun _ => ⟨_,Search.own pre.date rfl,.data⟩

theorem Ready.allocate (pre : Ready swapped w) (valid : e.Valid) :
    ∃ i t, Created realm w e i t ∧ Ready swapped t ∧ callable i = false := by
  obtain ⟨fresh,node,slot,ext⟩ := World.pushed w (DateRealm.plain realm) (some e)
  refine ⟨_,_,⟨rfl,pre.prototype,fresh,rfl,⟨node,slot,valid⟩,ext⟩,pre.keep ext,?_⟩
  have bound : ¬ w.heap.nodes.length < 11 :=
    Nat.not_lt_of_ge (Nat.le_of_lt (Heap.node_lt pre.last))
  rw [callable,decide_eq_false bound]
  rfl

end JsProof.Test262.DateAppearance

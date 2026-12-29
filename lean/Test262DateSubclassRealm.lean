import ObjectDateNewTarget
import Test262DateJSONRealm
import ObjectLineage

/-!
A single realm. The function expression has a fresh ordinary
prototype with a constructor back-reference. The two argument
lists and the two distinct Date objects are appended in order.
Only the constructor's own prototype property is reassigned.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.DateSubclass
open Objects Objects.Dates
open DateJSONRealm (put)
open DateHintRealm (fn)
open GeneratorMeta (V key)
open ConstructorRealm (instanceObject protoKey)
open ArrayCallback.Dense (base buffer)
open Values (Number)

abbrev W := World Nat

def realm := {DateJSONRealm.realm with
  calls := fun i => DateJSONRealm.realm.calls i || (21 ≤ i && i ≤ 23)}

def reflectObject := put {prototype := some 7} "construct" 21
def objectCtor := put (put fn "defineProperty" 13) "getPrototypeOf" 22
def child (v : V) := fn.put protoKey (.data v true false false)
def childProto := put {prototype := some 7} "constructor" 23
def initial : W :=
  let u := DateJSONRealm.world (0 : Nat) [reflectObject,fn,fn,child (.object 24),childProto]
  {u with heap := u.heap.setNode 12 objectCtor}

def methods (w : W) :=
  DateRealm.Live realm .getTime w ∧
  IntrinsicOwn.Reads w.heap 20 (key "construct") (.object 21) ∧ realm.calls 21 = true ∧
  IntrinsicOwn.Reads w.heap 12 (key "getPrototypeOf") (.object 22) ∧ realm.calls 22 = true

def callbacks : Calls Nat := fun i _ _ h =>
  if i = 23 then (.normal .undef,{h with extra := h.extra+1}) else (.typeError,h)

def ops : ConstructorRealm.Ops Nat :=
  ⟨callbacks,fun i => if i = 23 then some ⟨7,3⟩ else none,2⟩

def fallback : ConstructorRealm.Default := fun _ => 1
def enabled : Reflection.Construct.Enabled Nat := fun _ i => decide (i = 0 ∨ i = 23)

def arg (x : Number) := buffer (some 8) [.primitive (.number x)]
def args (w : W) (x : Number) := w.push (arg x) none
def made (w : W) (x : Number) (p : ObjectId) :=
  (args w x).push (instanceObject p) (some (TimeClip.run x))
def first (x : Number) := made initial x 24
def replace (x : Number) : W :=
  {first x with heap := (first x).heap.setNode 23 (child (.primitive .null))}
def second (x y : Number) := made (replace x) y 1

theorem ready {w : W} (owner : w.heap.node 0 = some DateHintRealm.owner)
    (proto : w.heap.node 1 = some DateJSONRealm.proto)
    (getTime : w.heap.node 2 = some fn) (call : w.heap.node 3 = some (DateRealm.Example.box "call" 4))
    (error : w.heap.node 5 = some (DateRealm.Example.box "constructor" 6)) (bare : w.internal 1 = none)
    (reflect : w.heap.node 20 = some reflectObject)
    (obj : w.heap.node 12 = some objectCtor) : methods w :=
  ⟨⟨⟨_,owner,rfl⟩,⟨_,proto,rfl⟩,⟨_,getTime,rfl,rfl⟩,⟨_,call,rfl⟩,rfl,rfl,rfl,
    ⟨_,error,rfl⟩,bare⟩,
    IntrinsicOwn.HasSlot.read (show IntrinsicOwn.HasSlot w.heap 20 (key "construct")
      (.data (.object 21) true false true) from ⟨_,reflect,rfl⟩),rfl,
    IntrinsicOwn.HasSlot.read (show IntrinsicOwn.HasSlot w.heap 12 (key "getPrototypeOf")
      (.data (.object 22) true false true) from ⟨_,obj,rfl⟩),rfl⟩

structure Changed (x : Number) : Prop where
  old : (first x).heap.node 23 = some (child (.object 24))
  write : ∀ c, Set c (first x).heap 23 protoKey (.primitive .null) (.object 23) 1
    (.normal true,(replace x).heap)
  newValue : (replace x).heap.node 23 = some (child (.primitive .null))
  kept : (replace x).heap.node 26 = some (instanceObject 24)
  slot : (replace x).internal 26 = some (TimeClip.run x)

theorem changed (x : Number) : Changed x :=
  ⟨rfl,fun _ => set_iff.mpr rfl,rfl,rfl,rfl⟩

end JsProof.Test262.DateSubclass

import Test262IntrinsicVerifyShape

/-!
Small projected layouts for every site. Distinct nodes represent the
global object, namespace or constructor, prototype, tested value object,
and Symbol binding. A layout for a global does not need every node.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntrinsicVerify
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def Tag.ref : Tag → V
  | .symbol => .symbol 0
  | _ => .object 3

def Tag.caps (t : Tag) : Capabilities :=
  ⟨fun i => i == 3 && match t with | .function => true | _ => false,
    fun _ => false,fun _ eq => by cases eq⟩

theorem Tag.tagged (t : Tag) : Tagged t.caps t t.ref := by
  cases t with
  | symbol => exact .symbol
  | object => exact .object rfl
  | function => exact .function rfl

def Target.index : Target → ObjectId
  | .path (.global _) => 0
  | .path (.field _ _) => 1
  | .path (.member _ _) | .symbolic _ _ => 2

def Target.prop : Target → Key
  | .path (.global k) | .path (.field _ k) | .path (.member _ k) => key k
  | .symbolic _ _ => .symbol 0

def Slot.index (x : Target) : Slot → ObjectId
  | .direct => x.index
  | _ => 3

def Slot.prop (x : Target) : Slot → Key
  | .direct => x.prop
  | .name _ => key "name"
  | .length _ => key "length"

def valueNode (x : Target) (s : Site) : Object :=
  ({} : Object).put x.prop (.data s.tag.ref s.mutable false s.mutable)

def link (name : String) (id : ObjectId) (w : Bool) : Object :=
  ({} : Object).put (key name) (.data (.object id) w false w)

def top (s : Site) (x : Target) : Object :=
  match x with
  | .path (.global _) => valueNode x s
  | .path (.field name _) | .path (.member name _) => link name 1 true
  | .symbolic name _ => (link "Symbol" 4 true).put (key name) (.data (.object 1) true false true)

def ownerNode (s : Site) (x : Target) : Object :=
  match x with
  | .path (.field _ _) => valueNode x s
  | _ => link "prototype" 2 false

def fnNode (x : Target) (s : Site) : Object :=
  ({} : Object).put (s.slot.prop x) (s.descriptor s.tag.ref)

def symbolNode : Target → Object
  | .symbolic _ sym => ({} : Object).put (key sym) (.data (.symbol 0) false false false)
  | _ => {}

def layout (x : Target) (s : Site) : Layout Unit :=
  ⟨⟨[top s x,ownerNode s x,valueNode x s,fnNode x s,symbolNode x],()⟩,
    0,s.tag.caps,x.index,x.prop,s.tag.ref,s.slot.index x,s.slot.prop x⟩

theorem primary_present (x : Target) (s : Site) :
    IntrinsicOwn.HasSlot (layout x s).heap x.index x.prop
      (.data s.tag.ref s.mutable false s.mutable) := by
  refine ⟨valueNode x s,?_,Object.own_put _ _ _⟩
  cases x with
  | path p => cases p <;> rfl
  | symbolic _ _ => rfl

theorem placement (x : Target) (s : Site) (coherent : s.Cohesive) :
    s.slot.Located (layout x s) := by
  rw [Site.Cohesive] at coherent
  cases loc : s.slot with
  | direct => rw [Slot.Located,layout,loc]; exact ⟨rfl,rfl⟩
  | name _ =>
    rw [loc] at coherent
    change s.tag = .function at coherent
    rw [Slot.Located,layout,loc,coherent]; exact ⟨rfl,rfl⟩
  | length _ =>
    rw [loc] at coherent
    change s.tag = .function at coherent
    rw [Slot.Located,layout,loc,coherent]; exact ⟨rfl,rfl⟩

theorem entry_present (x : Target) (s : Site) :
    IntrinsicOwn.HasSlot (layout x s).heap (layout x s).holder (layout x s).attr
      (s.descriptor (layout x s).value) := by
  change IntrinsicOwn.HasSlot (layout x s).heap (s.slot.index x) (s.slot.prop x)
    (s.descriptor s.tag.ref)
  cases pos : s.slot with
  | direct =>
    rw [Site.descriptor,Site.writable,Site.configurable,pos]
    exact primary_present x s
  | name _ | length _ =>
    refine ⟨fnNode x s,rfl,?_⟩
    rw [fnNode,pos]
    exact Object.own_put _ _ _
end JsProof.Test262.IntrinsicVerify

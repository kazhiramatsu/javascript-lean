import Test262ClassSuperRead

/-!
Class construction, distinct method identities and home objects.
For static members the constructor is the receiver. For instance
members the default derived constructor creates an ordinary receiver
using the prototype from the actual newTarget.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassSuper
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain constant)
open Objects.Compound.Property (Expression Hooks)
open SuperMethod (Scope Name)
open JsProof.Test262.Runtime (Lexeme)

def home (stat : Bool) (cls : Layout) := if stat then cls.ctor else cls.prototype

def Member.arity : Member → Nat
  | .setter .. => 1
  | _ => 0

def Member.descriptor (fn : ObjectId) : Member → Descriptor
  | .method => .data (.object fn) true false true
  | .getter => .accessor (some fn) none false true
  | .setter .. => .accessor none (some fn) false true

structure Site where
  scope : Scope
  method : ObjectId
  getter : ObjectId
  child : ObjectId
  heap : World

def derived (b c : Layout) : ClassDefault.Class := .derived c (.base b .empty) .default

def receiver (stat : Bool) (b c : Layout) (h : World) : Option (ObjectId × World) :=
  if stat then some (c.ctor,h) else (derived b c).build h [] c.ctor

theorem instance_receiver {b c : Layout} {h t : World} {id : ObjectId}
    (ran : receiver false b c h = some (id,t)) :
    ClassDefault.Creates h (derived b c) [] c.ctor id t ∧
      ClassDefault.Creates h (.base b .empty) [] c.ctor id t := by
  have created : ClassDefault.Creates h (derived b c) [] c.ctor id t :=
    ClassDefault.creates_iff.mp ran
  exact ⟨created,ClassDefault.default_forwards created⟩

theorem static_receiver (b c : Layout) (h : World) :
    receiver true b c h = some (home true c,h) := rfl

def Trial.setup (p : Trial) : Option Site := do
  let (b,h) ← ClassDefault.newClass Delete.initial "B" 0 none
  let parent := home p.isStatic b
  let o ← h.node parent
  let (m,h) := h.allocate (ObjectBox.functionObject 0)
  let (g,h) := h.allocate (ObjectBox.functionObject 0)
  let o := o.put (key "method") (.data (.object m) true false true)
  let h := h.setNode parent (o.put (key "x") (.accessor (some g) none false true))
  let (c,h) ← ClassDefault.newClass h "C" 0 (some b)
  let owner := home p.isStatic c
  let obj ← h.node owner
  let (fn,h) := h.allocate (ObjectBox.functionObject p.child.arity)
  let h := h.setNode owner (obj.put (key (p.child.field p.isStatic)) (p.child.descriptor fn))
  let (self,t) ← receiver p.isStatic b c h
  return ⟨⟨owner,self,true⟩,m,g,fn,t⟩

def Trial.name (p : Trial) := p.child.field p.isStatic
def Trial.memberKey (p : Trial) := key p.name
def Site.hit (s : Site) (p : Trial) : Found := ⟨s.scope.home,p.child.descriptor s.child⟩

def Site.enter (s : Site) (p : Trial) : Bool :=
  decide (search s.heap s.scope.self p.memberKey s.heap.nodes.length = some (some (s.hit p)))

def Entered (s : Site) (p : Trial) : Prop :=
  Search s.heap s.scope.self p.memberKey s.heap.nodes.length (some (s.hit p))

theorem enter_iff {s : Site} {p : Trial} : s.enter p = true ↔ Entered s p :=
  ⟨fun ok => search_iff.mpr (of_decide_eq_true ok),fun ok => decide_eq_true (search_iff.mp ok)⟩
end JsProof.Test262.ClassSuper

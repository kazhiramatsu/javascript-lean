import ObjectGlobalVar
import Test262RegExpModifierCreate

/-! ECMA-262 (2025) §§13.2.7.3 and 22.2.3.1. A declaration
reserves its Script cell before any initializer. The assignment
after construction retains the receiver, identity and original flags. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpBirth
open Objects
open StringScripts (getter)
open StringFlags (Realm)
open RegExpIterator (globalId)
open RegExpModifier (Source createRx Entered entered)
open RegExpContext (Literal)
open PrimitiveHome (key)

structure Binding where
  name : String
  source : Source
  deriving Lean.ToExpr

def declare (r : Realm) (name : String) : Option Realm := do
  return {r with heap := ← GlobalVar.introduce globalId r.heap (key name)}

def Declared (r : Realm) (name : String) (t : Realm) :=
  r.scope = t.scope ∧ ∀ strict, GlobalVar.Introduced globalId strict r.heap (key name) t.heap

theorem declared (ok : declare r name = some t) : Declared r name t := by
  obtain ⟨_,hit,done⟩ := Assign.bind_some_iff.mp ok
  cases done
  exact ⟨rfl,GlobalVar.introduced hit⟩

structure Frame where
  parsed : Literal
  id : ObjectId
  realm : Realm

def create (r : Realm) (b : Binding) : Option Frame := do
  let (p,i,t) ← createRx r b.source
  if i ≠ globalId then
    let h ← GlobalVar.place globalId t.heap (key b.name) (.object i)
    return ⟨p,i,{t with heap := h}⟩
  else none

structure Created (r : Realm) (b : Binding) (v : Frame) : Prop where
  evaluation : ∃ t, Entered r b.source v.parsed v.id t ∧ t.scope = v.realm.scope ∧
    ∀ strict, GlobalVar.Placed globalId getter strict t.heap (key b.name)
      (.object v.id) v.realm.heap
  distinct : v.id ≠ globalId
  fresh : r.heap.node v.id = none
  target : v.realm.heap.node v.id = some StringFlags.literal
  slot : StringFlags.original v.realm.scope v.id = some v.parsed.flags
  flags : v.parsed.flags = b.source.x.code
  frame : ∀ j o, j ≠ globalId → r.heap.node j = some o → v.realm.heap.node j = some o

theorem place_frame (ok : GlobalVar.place globalId h k v = some u) (ne : j ≠ globalId) :
    u.node j = (h : StringScripts.World).node j := by
  obtain ⟨o,_,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,_,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  exact Heap.node_setNode_other _ ne _

theorem created (ok : create r b = some v) : Created r b v := by
  obtain ⟨⟨p,i,t⟩,make,rest⟩ := Assign.bind_some_iff.mp ok
  dsimp only at rest
  split at rest
  next ne =>
    obtain ⟨_,placed,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    have a := entered make
    obtain ⟨_,_,_,_,_,parsed,_⟩ := a.initialized
    exact ⟨⟨t,a,rfl,GlobalVar.placed getter placed⟩,ne,a.fresh,
      (place_frame placed ne).trans a.receiver,a.flags,parsed.flags,
      fun j o diff was => (place_frame placed diff).trans (a.frame j o was)⟩
  next => cases rest

theorem Created.separate (left : Created r b v) (right : Created v.realm d w) :
    v.id ≠ w.id := by
  intro eq
  have hit := left.target
  rw [eq,right.fresh] at hit
  cases hit

theorem Created.preserves (left : Created r b v) (right : Created v.realm d w) :
    w.realm.heap.node v.id = some StringFlags.literal :=
  right.frame _ _ left.distinct left.target

end JsProof.Test262.RegExpBirth

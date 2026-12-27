import Test262SuperMethodLookup

/-!
Parent method, inherited accessor and ordinary instance calls. The
method returns the actual argument passed as this. The inherited getter
receives the same value through [[Get]], never the parent object.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SuperMethod
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain constant)
open Objects.Compound.Property (Expression Hooks)
open JsProof.Test262.Runtime (Lexeme)

structure CallSite where
  scope : Scope
  method : ObjectId
  getter : Option ObjectId
  heap : World

def Host.enumerable : Host → Bool
  | .cls => false
  | .literal => true

def callbacks (host : Host) (h : World) (id : ObjectId) :
    Option (ObjectId × ObjectId × World) := do
  let o ← h.node id
  let (fn,t) := h.allocate (ObjectBox.functionObject 0)
  let (getter,t) := t.allocate (ObjectBox.functionObject 0)
  let o := o.put (key "getThis") (.data (.object fn) true host.enumerable true)
  let o := o.put (key "This") (.accessor (some getter) none host.enumerable true)
  return (fn,getter,t.setNode id o)

def classSite : Option CallSite := do
  let (a,t) := declare Delete.initial none
  let (fn,getter,t) ← callbacks .cls t a.prototype
  let (b,t) := declare t (some a)
  let (method,t) ← install .cls t b.prototype
  let s ← enter true t b.prototype b.prototype method
  return ⟨s,fn,some getter,t⟩

def objectSite (strict : Bool) : Option CallSite := do
  let (a,t) := Delete.initial.allocate (ordinary [])
  let (fn,getter,t) ← callbacks .literal t a
  let (b,t) := t.allocate (ordinary [])
  let (method,t) ← install .literal t b
  let t ← parent t b a
  let s ← enter strict t b b method
  return ⟨s,fn,some getter,t⟩

def instanceSite : Option CallSite := do
  let (home,self,t) ← Delete.enterMethod
  let o ← t.node home
  let some base := o.prototype | none
  let .object before ← ObjectBox.read t base (key "method") | none
  let .object after ← ObjectBox.read t home (key "method") | none
  guard (decide (home ≠ self))
  guard (decide (before ≠ after))
  let s ← enter true t home self after
  return ⟨s,before,none,t⟩

def CallSite.invoke (site : CallSite) : Invoke := fun h fn self => do
  guard (decide (fn = .object site.method))
  guard (decide (h.node site.method = some (ObjectBox.functionObject 0)))
  return (.normal self,h)

def CallSite.hooks (site : CallSite) : Hooks State := {plain with
  calls := fun id self args h =>
    if site.getter = some id ∧ args = [] then (.normal self,h) else (.typeError,h)}

def CallSite.accessor (site : CallSite) (h : World) : Option Name → Option World
  | none => some h
  | some field => do
    let s := site.scope
    let (.normal v,t) ← SuperRef.evaluate site.hooks s.home s.receiver field.index h | none
    guard (decide (v = .object s.self))
    return t

def CallSite.run (site : CallSite) (method : Name) (getter : Option Name) : Option World := do
  let s := site.scope
  let (.normal v,t) ← SuperRef.call site.hooks s.home s.receiver method.index site.invoke site.heap
    | none
  guard (decide (v = .object s.self))
  site.accessor t getter

def CallSite.ReadGetter (site : CallSite) (h t : World) : Option Name → Prop
  | none => t = h
  | some field => Gets site.hooks site.scope field h (.object site.scope.self) t

def CallSite.Passed (site : CallSite) (method : Name) (getter : Option Name) (t : World) : Prop :=
  ∃ h, Calls site.hooks site.scope method site.invoke site.heap (.object site.scope.self) h ∧
    site.ReadGetter h t getter

variable {site : CallSite} {method : Name} {getter : Option Name} {h t : World}

theorem accessor_iff : site.accessor h getter = some t ↔ site.ReadGetter h t getter := by
  cases getter with
  | none =>
    constructor
    · intro eq;cases eq;rfl
    · intro eq;cases eq;rfl
  | some field =>
    rw [CallSite.accessor]
    constructor
    · intro ok
      obtain ⟨⟨status,_⟩,ran,ok⟩ := unpack ok
      cases status <;> try cases ok
      obtain ⟨_,eq,done⟩ := unpack ok
      cases done
      rw [of_decide_eq_true (guarded eq)] at ran
      exact get_iff.mp ran
    · intro ok
      refine repack (get_iff.mpr ok) (repack (x := ()) ?_ rfl)
      rw [decide_eq_true rfl];rfl

theorem site_iff :
    site.run method getter = some t ↔ site.Passed method getter t := by
  unfold CallSite.run
  constructor
  · intro ok
    obtain ⟨⟨status,_⟩,ran,ok⟩ := unpack ok
    cases status <;> try cases ok
    obtain ⟨_,eq,next⟩ := unpack ok
    rw [of_decide_eq_true (guarded eq)] at ran
    exact ⟨_,call_iff.mp ran,accessor_iff.mp next⟩
  · rintro ⟨_,ran,next⟩
    refine repack (call_iff.mpr ran) (repack (x := ()) ?_ (accessor_iff.mpr next))
    rw [decide_eq_true rfl];rfl

theorem method_identity (ok : site.Passed method getter t) :
    ∃ u, Gets site.hooks site.scope method site.heap (.object site.method) u ∧
      u.node site.method = some (ObjectBox.functionObject 0) ∧ site.ReadGetter u t getter := by
  obtain ⟨_,⟨_,_,read,called⟩,more⟩ := ok
  obtain ⟨_,fn,called⟩ := unpack called
  obtain ⟨_,node,done⟩ := unpack called
  cases done
  rw [of_decide_eq_true (guarded fn)] at read
  exact ⟨_,read,of_decide_eq_true (guarded node),more⟩

theorem getter_identity {id : ObjectId} (actual : site.getter = some id) (self : V) :
    site.hooks.calls id self [] h = (.normal self,h) := by
  change (if site.getter = some id ∧ ([] : List V) = [] then _ else _) = _
  rw [ite_eq_left ⟨actual,rfl⟩]

def receiverSite (strict : Bool) : Host → Option CallSite
  | .cls => classSite
  | .literal => objectSite strict

def CallSite.Inherits (site : CallSite) (host : Host) : Prop :=
  let s := site.scope
  ∃ o p g, s.home = s.self ∧ site.heap.node s.home = some o ∧
    o.prototype = some p ∧ p ≠ s.self ∧ site.getter = some g ∧
    Search site.heap p (key "getThis") site.heap.nodes.length
      (some ⟨p,.data (.object site.method) true host.enumerable true⟩) ∧
    Search site.heap p (key "This") site.heap.nodes.length
      (some ⟨p,.accessor (some g) none host.enumerable true⟩) ∧
    site.hooks.calls g (.object s.self) [] site.heap = (.normal (.object s.self),site.heap)

set_option maxHeartbeats 1500000
theorem both_paths (strict : Bool) (host : Host) :
    ∃ site, receiverSite strict host = some site ∧ site.Inherits host := by
  cases host <;>
    exact ⟨_,rfl,_,_,_,rfl,rfl,rfl,of_decide_eq_true rfl,rfl,
      search_iff.mpr rfl,search_iff.mpr rfl,rfl⟩

theorem own_receiver :
    ∃ site, instanceSite = some site ∧ site.scope.home ≠ site.scope.self ∧
      site.run (.dot "method") none = some site.heap :=
  ⟨_,rfl,of_decide_eq_true rfl,rfl⟩

end JsProof.Test262.SuperMethod

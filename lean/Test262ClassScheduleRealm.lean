import Test262ClassScheduleEffects

/-!
The installed class stores concrete keys and initializer code, never
raw name expressions. A fresh receiver is allocated from the current
newTarget for each construction. A setter on the empty base class is
represented as an ordinary inherited accessor.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassSchedule
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open Objects.ClassDefinition (Parent Heritage Defined method)
open JsProof.Test262.Runtime (Lexeme)
open Objects.ClassDefinition (Field Pending Captured Filled Interrupted)
open Classes.Fields (Scalar)
open ClassStatic (blank)

structure SavedClass where
  name : String
  layout : Layout
  parent : Option ObjectId
  pending : List Saved

structure Machine where
  heap : World
  classes : List SavedClass := []
  super : Option Layout := none

def fresh (h : World) (name : String) : Option Unit :=
  guard (decide (ObjectBox.lookup h name = none))

def Machine.base (m : Machine) : Option Machine := do
  fresh m.heap "Super"
  let (s,h) ← blank m.heap "Super"
  let (setter,t) := h.allocate (ObjectBox.functionObject 1)
  let w ← ClassBuild.define t s.prototype (key "f") (.accessor none (some setter) false true)
  return {m with heap := put w "Super" (.object s.ctor),super := some s}

def Machine.prepare (m : Machine) (d : Declaration) :
    Option (Option ObjectId × Layout × World) := do
  fresh m.heap d.name
  if d.inherited then
    let layout ← m.super
    guard (decide (ObjectBox.lookup m.heap "Super" = some (.object layout.ctor)))
    let (parent,t) ← ClassBuild.extendsParent m.heap layout.ctor
    let (cls,w) ← ClassBuild.build t d.name parent
    return (some layout.ctor,cls,w)
  let (cls,t) ← blank m.heap d.name
  return (none,cls,t)

def Machine.remember (m : Machine) (d : Declaration) (parent : Option ObjectId)
    (cls : Layout) (ps : List Saved) (h : World) : Machine :=
  {m with
    heap := put h d.name (.object cls.ctor)
    classes := ⟨d.name,cls,parent,ps⟩::m.classes}

def Machine.define (m : Machine) (d : Declaration) : Option Machine := do
  let (parent,cls,h) ← m.prepare d
  let (ps,w) ← captureFields h d.items
  let z ← applyFields true cls.ctor w ps
  return m.remember d parent cls ps z

def Declared (m : Machine) (d : Declaration) (n : Machine) :=
  ∃ parent cls h ps w z, m.prepare d = some (parent,cls,h) ∧
    Captured plain eval h d.items ps w ∧ Filled init cls.ctor w (selected true ps) z ∧
    m.remember d parent cls ps z = n

def Machine.find (m : Machine) (name : String) : Option SavedClass := do
  let b ← m.classes.find? (fun cls => decide (cls.name = name))
  guard (decide (ObjectBox.lookup m.heap name = some (.object b.layout.ctor)))
  return b

def SavedClass.allocate (cls : SavedClass) (h : World) : Option (ObjectId × World) :=
  match cls.parent with
  | none => ClassDefault.base .empty h [] cls.layout.ctor
  | some base => ClassDefault.defaultBuild cls.layout.ctor base (ClassDefault.base .empty)
      h [] cls.layout.ctor

def Allocation (cls : SavedClass) (h : World) (id : ObjectId) (t : World) :=
  (∀ base, cls.parent = some base → ClassDefault.parent cls.layout.ctor h = (.ok base,h)) ∧
    ClassDefault.Built .empty h [] cls.layout.ctor id t

def Machine.construct (m : Machine) (dest name : String) : Option Machine := do
  fresh m.heap dest
  let b ← m.find name
  let (id,h) ← b.allocate m.heap
  let t ← applyFields false id h b.pending
  return {m with heap := put t dest (.object id)}

def Constructed (m : Machine) (dest name : String) (n : Machine) :=
  fresh m.heap dest = some () ∧
  ∃ b id h t, m.find name = some b ∧ Allocation b m.heap id h ∧
    Filled init id h (selected false b.pending) t ∧
    {m with heap := put t dest (.object id)} = n

variable {m n : Machine} {d : Declaration} {b : SavedClass} {h t : World}
  {id : ObjectId} {dest name : String}

theorem declared_iff : m.define d = some n ↔ Declared m d n := by
  constructor
  · intro ok
    obtain ⟨⟨_,_,_⟩,ready,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,keys,ok⟩ := unpack ok
    obtain ⟨_,fields,done⟩ := unpack ok
    cases done
    exact ⟨_,_,_,_,_,_,ready,capture_iff.mp keys,applied_iff.mp fields,rfl⟩
  · rintro ⟨_,_,_,_,_,_,ready,keys,fields,rfl⟩
    exact repack ready (repack (capture_iff.mpr keys) (repack (applied_iff.mpr fields) rfl))

theorem allocation_iff : b.allocate h = some (id,t) ↔ Allocation b h id t := by
  unfold SavedClass.allocate Allocation
  cases b.parent with
  | none =>
    constructor
    · intro ok;exact ⟨fun _ bad => (by cases bad),ClassDefault.built_iff.mp ok⟩
    · intro ok;exact ClassDefault.built_iff.mpr ok.2
  | some base =>
    constructor
    · intro ok
      obtain ⟨parent,_,forward,built⟩ := ClassDefault.default_iff.mp ok
      cases forward
      exact ⟨fun _ eq => (by cases eq;exact parent),ClassDefault.built_iff.mp built⟩
    · intro ok
      exact ClassDefault.default_iff.mpr ⟨ok.1 base rfl,[],rfl,ClassDefault.built_iff.mpr ok.2⟩

theorem constructed_iff : m.construct dest name = some n ↔ Constructed m dest name n := by
  constructor
  · intro ok
    obtain ⟨⟨⟩,new_,ok⟩ := unpack ok
    obtain ⟨_,found,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,made,ok⟩ := unpack ok
    obtain ⟨_,done,ok⟩ := unpack ok
    cases ok
    exact ⟨new_,_,_,_,_,found,allocation_iff.mp made,applied_iff.mp done,rfl⟩
  · rintro ⟨new_,_,_,_,_,found,made,done,rfl⟩
    exact repack new_ (repack found
      (repack (allocation_iff.mpr made) (repack (applied_iff.mpr done) rfl)))
end JsProof.Test262.ClassSchedule

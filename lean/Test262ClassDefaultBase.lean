import Test262ClassDefaultRead

/-!
Ordinary base constructor effects on the precise receiver allocated from
newTarget.prototype. All global writes require an initialized slot. No
constructor in this fragment dynamically evaluates code or changes a class.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassDefault
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain)
open JsProof.Test262.Runtime (Lexeme)

abbrev Build := World → List V → ObjectId → Option (ObjectId × World)

def argument : List V → V
  | x::_ => x
  | [] => .undef

def increment (h : World) (name : String) : Option World := do
  let .primitive (.number n) ← ObjectBox.lookup h name | none
  let sum ← Compound.ArithmeticNumber.sum n (.ofNat 1)
  return put h name (.primitive (.number sum))

def putField (h : World) (self : ObjectId) (name : String) (v : V) : Option World := do
  let (.normal true,t) ← Objects.set plain.calls h self (key name) v (.object self) h.nodes.length
    | none
  return t

theorem field_iff {h t : World} {self : ObjectId} {name : String} {v : V} :
    putField h self name v = some t ↔
      Objects.Set plain.calls h self (key name) v (.object self) h.nodes.length (.normal true,t) := by
  constructor
  · intro ok
    obtain ⟨⟨tag,_⟩,written,done⟩ := unpack ok
    cases tag with
    | normal b => cases b <;> cases done; exact Objects.set_iff.mpr written
    | _ => cases done
  · intro ok
    exact repack (Objects.set_iff.mp ok) rfl

def prototypeOf (h : World) (v : V) : Option V := do
  let (.normal proto,_) ← Lineage.objectGet ObjectBox.realm h v | none
  return proto

def checkOwner (h : World) (self : ObjectId) (name : String) : Option Unit := do
  let .object id ← ObjectBox.lookup h name | none
  let actual ← prototypeOf h (.object self)
  guard (decide (ObjectBox.read h id (key "prototype") = some actual))

def rememberThis (h : World) (self : ObjectId) (keep : Bool) : Option World := do
  if keep then
    guard (ObjectBox.lookup h "that").isSome
    return put h "that" (.object self)
  return h

def capture (h : World) (self : ObjectId) (args : List V) (keepThis : Bool) : Option World := do
  let t ← rememberThis h self keepThis
  guard (ObjectBox.lookup t "args").isSome
  let (id,w) := t.allocate (Objects.Arguments.visible ObjectBox.Brand.ordinary.prototype args)
  return put w "args" (.object id)

def Body.run (h : World) (self : ObjectId) (args : List V) : Body → Option (ObjectId × World)
  | .empty => some (self,h)
  | .giveObj => do
    let .object id ← ObjectBox.lookup h "obj" | none
    return (id,h)
  | .capture keep => do return (self,← ClassDefault.capture h self args keep)
  | .field name => do return (self,← putField h self name (argument args))
  | .pair => do
    let t ← putField h self "x" (argument args)
    return (self,← putField t self "y" (argument args.tail))
  | .count => do return (self,← increment h "calls")
  | .inside owner => do
    checkOwner h self owner
    return (self,← increment h "count")

def base (body : Body) : Build := fun h args target => do
  let (.normal (.object proto),t) ← Objects.get plain.calls h target (key "prototype")
    (.object target) h.nodes.length | none
  let (self,w) := t.allocate {prototype := some proto}
  body.run w self args

def Built (body : Body) (h : World) (args : List V) (target self : ObjectId) (w : World) :=
  ∃ proto t, Get plain.calls h target (key "prototype") (.object target) h.nodes.length
    (.normal (.object proto),t) ∧
    body.run (t.allocate {prototype := some proto}).2 t.nodes.length args = some (self,w)

variable {h t w : World} {target self : ObjectId} {body : Body} {args : List V}

theorem built_iff : base body h args target = some (self,w) ↔ Built body h args target self w := by
  constructor
  · intro ok
    obtain ⟨⟨tag,t⟩,read,rest⟩ := unpack ok
    cases tag with
    | normal v =>
      cases v with
      | object => exact ⟨_,_,get_iff.mpr read,rest⟩
      | _ => cases rest
    | _ => cases rest
  · rintro ⟨_,_,got,ran⟩
    exact repack (get_iff.mp got) ran

theorem captured {keep : Bool} (ok : capture h self args keep = some t) :
    ∃ id, ObjectBox.lookup t "args" = some (.object id) ∧
      t.node id = some (Objects.Arguments.visible ObjectBox.Brand.ordinary.prototype args) ∧
      (keep = true → ObjectBox.lookup t "that" = some (.object self)) := by
  unfold capture at ok
  obtain ⟨u,bind,ok⟩ := unpack ok
  obtain ⟨_,_,done⟩ := unpack ok
  cases done
  refine ⟨u.nodes.length,rfl,?_,?_⟩
  · exact u.node_allocate (Objects.Arguments.visible ObjectBox.Brand.ordinary.prototype args)
  · intro status
    rw [rememberThis,status] at bind
    obtain ⟨_,_,eq⟩ := unpack bind
    cases eq
    rfl

theorem field_written {name : String} (ok : Built (.field name) h args target self w) :
    ∃ proto t, Get plain.calls h target (key "prototype") (.object target) h.nodes.length
      (.normal (.object proto),t) ∧ self = t.nodes.length ∧
      let allocated := (t.allocate {prototype := some proto}).2
      Objects.Set plain.calls allocated self (key name) (argument args) (.object self)
        allocated.nodes.length (.normal true,w) := by
  obtain ⟨proto,t,read,ran⟩ := ok
  rw [Body.run] at ran
  obtain ⟨_,set,done⟩ := unpack ran
  cases done
  exact ⟨proto,t,read,rfl,field_iff.mp set⟩
end JsProof.Test262.ClassDefault

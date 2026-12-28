import Test262LiteralSuperExecution

/-!
The child prototype changes only after the two methods have acquired home objects. Inherited calls are distinct from direct calls on the parent. Accessor observations use ordinary [[Get]] and [[Set]] on the child.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LiteralSuper
open Values (Text Datum Number)
open Objects (Key ObjectId Heap Descriptor Object)
open GeneratorMeta (num str key ascii fn)
open LiteralMethod (Closure Registry fresh retrieve)
open GeneratorMeta (unpack repack)

structure Pair where
  parentCode : Base
  parentName : String := "method"
  name : String := "method"
  parentKind : LiteralMethod.Kind := .ordinary
  kind : LiteralMethod.Kind := .ordinary
  parentArity : Nat := 0
  arity : Nat := 0
  initialSlot : Option V := none
  target : Target

structure Layout where
  proto : ObjectId
  home : ObjectId
  baseFn : ObjectId
  fn : ObjectId

def prepareSlot (h : Store) (proto : ObjectId) : Option V → Option Store
  | none => some h
  | some v => LiteralMethod.data h proto (key "_x") v

def setup (strict : Bool) (p : Pair) : Option (Layout × Store) := do
  let (proto,h) := initial.allocate fresh
  let h ← prepareSlot h proto p.initialSlot
  let (f,h) ← install h p.parentName ⟨proto,p.parentKind,strict,p.parentArity,.base p.parentCode⟩
  let (home,h) := h.allocate fresh
  let (g,h) ← install h p.name ⟨home,p.kind,strict,p.arity,.inheritFrom p.target⟩
  pure (⟨proto,home,f,g⟩,h)

def build (strict : Bool) (p : Pair) : Option (Layout × Store) := do
  let (l,h) ← setup strict p
  pure (l,← connect h l.home l.proto)

theorem prepared {strict p l t} (ok : build strict p = some (l,t)) :
    ∃ h, setup strict p = some (l,h) ∧
      Objects.Prototypes.Modified h l.home (some l.proto) (.normal true,t) ∧
      t.extra = h.extra ∧ (∃ o, t.node l.home = some o ∧ o.prototype = some l.proto) ∧
      retrieve l.fn t.extra.methods = some ⟨l.home,p.kind,strict,p.arity,.inheritFrom p.target⟩ := by
  obtain ⟨⟨s,h⟩,ready,ok⟩ := unpack ok
  obtain ⟨u,linked,ok⟩ := unpack ok
  cases ok
  have seen := current linked
  refine ⟨h,ready,changed linked,seen.2.1,seen.1,?_⟩
  rw [seen.2.1]
  unfold setup at ready
  obtain ⟨w,_,ready⟩ := unpack ready
  obtain ⟨⟨_,x⟩,_,ready⟩ := unpack ready
  obtain ⟨⟨g,y⟩,added,ready⟩ := unpack ready
  cases ready
  exact (installed added).1

def callChild (h : Store) (home : ObjectId) (name : String) (args : List V) :
    Option (V × Store) := do
  let (.object id,t) ← plain h home (key name) | none
  invoke t id home args

def callParent (h : Store) (proto : ObjectId) (args : List V) : Option (V × Store) := do
  let (.object id,t) ← plain h proto (key "method") | none
  parent t id (.object proto) args

def active (h : Store) (home : ObjectId) : Option ObjectId := do
  (← h.node home).prototype

def access : Objects.Calls Memory := fun f self args h =>
  match self with
  | .object recv =>
    match invoke h f recv args with
    | some (v,t) => (.normal v,t)
    | none => invalid h
  | _ => invalid h

def readX (h : Store) (home : ObjectId) : Option (V × Store) := do
  let (.normal v,t) ← Objects.get access h home (key "x") (.object home) h.nodes.length | none
  guard t.extra.valid
  pure (v,t)

def writeX (h : Store) (home : ObjectId) (v : V) : Option (V × Store) := do
  let (.normal true,t) ← Objects.set access h home (key "x") v (.object home) h.nodes.length | none
  guard t.extra.valid
  pure (v,t)

theorem accessor_set {h home v y t} (ok : writeX h home v = some (y,t)) :
    Objects.Set access h home (key "x") v (.object home) h.nodes.length (.normal true,t) ∧
      t.extra.valid = true ∧ y = v := by
  obtain ⟨⟨ans,u⟩,seen,ok⟩ := unpack ok
  cases ans with
  | normal b =>
    cases b with
    | false => cases ok
    | true =>
      obtain ⟨_,yes,ok⟩ := unpack ok
      cases ok
      exact ⟨Objects.set_iff.mpr seen,GeneratorMeta.guarded yes,rfl⟩
  | _ => cases ok

theorem accessor_get {h home v t} (ok : readX h home = some (v,t)) :
    Objects.Get access h home (key "x") (.object home) h.nodes.length (.normal v,t) ∧
      t.extra.valid = true := by
  obtain ⟨⟨ans,u⟩,seen,ok⟩ := unpack ok
  cases ans with
  | normal b =>
    obtain ⟨_,yes,ok⟩ := unpack ok
    cases ok
    exact ⟨Objects.get_iff.mpr seen,GeneratorMeta.guarded yes⟩
  | _ => cases ok

end JsProof.Test262.LiteralSuper

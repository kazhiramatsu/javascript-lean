import Test262FunctionGateRealm

/-! The user constructor has an empty body and a writable prototype.
Its new instance can inherit through a dynamic function, inherit
directly from Function.prototype or receive a copied method. None of
these property operations supplies an internal [[Call]] method. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.FunctionGate
open Objects
open Objects.FunctionGate (Method)
open DescriptorScripts (Store V normalObject prototypeKey)

inductive Setup where
  | base
  | inheritProto
  | inheritFunction
  | copy (m : Method)
  deriving Repr, Lean.ToExpr

def instanceId : ObjectId := initial.nodes.length

def create (h : Store) : Option Store := do
  let .object p ← BoundInvocation.read h factory prototypeKey | none
  let (i,t) := h.allocate { prototype := some p }
  guard (i == instanceId)
  return t

def inheritFrom (i : ObjectId) : Option Store := do
  let h ← BoundInvocation.put initial factory prototypeKey (.object i)
  create h

def setup : Setup → Option Store
  | .base => some initial
  | .inheritProto => inheritFrom proto
  | .inheritFunction => inheritFrom compiled
  | .copy m => do
    let h ← create initial
    let v ← read h proto m
    BoundInvocation.put h instanceId (key m) v

theorem inherited (m : Method) : ∃ h, setup .inheritProto = some h ∧
    read h instanceId m = some (.object (methodId m)) ∧ active h instanceId = false := by
  cases m <;> exact ⟨_,rfl,rfl,rfl⟩

theorem compiled_inherited (m : Method) : ∃ h, setup .inheritFunction = some h ∧
    read h instanceId m = some (.object (methodId m)) ∧ active h instanceId = false := by
  cases m <;> exact ⟨_,rfl,rfl,rfl⟩

theorem copied (m : Method) : ∃ h, setup (.copy m) = some h ∧
    read h instanceId m = some (.object (methodId m)) ∧ active h instanceId = false := by
  cases m <;> exact ⟨_,rfl,rfl,rfl⟩

inductive Literal where
  | scalar (v : Values.Datum)
  | object
  | symbol
  deriving Repr, Lean.ToExpr

def materialize (h : Store) : Literal → V × Store
  | .scalar d => (.primitive d,h)
  | .object =>
    let (i,t) := h.allocate normalObject
    (.object i,t)
  | .symbol =>
    (.symbol h.extra.symbols,{h with extra := {h.extra with symbols := h.extra.symbols + 1}})

def arguments (h : Store) : List Literal → List V × Store
  | [] => ([],h)
  | x::xs =>
    let (v,s) := materialize h x
    let (vs,t) := arguments s xs
    (v::vs,t)

inductive Holder where
  | user
  | json
  | created
  deriving Repr, Lean.ToExpr

def Holder.id : Holder → ObjectId
  | .user => factory
  | .json => FunctionGate.json
  | .created => instanceId

inductive Site where
  | borrowed (m : Method) (receiver : Literal) (args : List Literal)
  | direct (base : Holder) (m : Method) (args : List Literal)
  | construct (dynamic : Bool) (m : Method)
  | typeQuery (base : Holder) (m : Method) (expected : Values.Text)
  deriving Repr, Lean.ToExpr

structure Program where
  init : Setup
  sites : List Site
  deriving Repr, Lean.ToExpr

def Site.compiles : Site → Bool
  | .construct dyn _ => dyn
  | _ => false

def Program.dynamic (p : Program) :=
  match p.init with
  | .inheritFunction => true
  | _ => p.sites.any Site.compiles

end JsProof.Test262.FunctionGate

import ObjectPrototypeBoundarySet
import ObjectProxySet
import ObjectIteratorIndexedData
import Test262PrototypeChange

/-! A single non-callable Proxy over an ordinary object and a fresh
ordinary handler. Both traps in this profile are user functions whose
entire body throws a new Test262Error. Lookup and forwarding depend
on the installed handler field, not the asserted outcome. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.PrototypeBoundary
open Objects
open DescriptorScripts (Store State V root normalObject)
open Assignments (ascii)

inductive Operation where
  | object | reflect | getter | assign
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Reference where
  | objectProto | null | owner | proxy | leaf
  deriving Repr, DecidableEq, Lean.ToExpr

structure Caught where
  operation : Operation
  setter : Bool
  named : Bool
  freshValue : Bool
  custom : Bool
  after : Option Reference
  deriving Repr, Lean.ToExpr

inductive Code where
  | caught (c : Caught)
  | shadow (expect : Reference)
  deriving Repr, Lean.ToExpr

structure Identity where
  target : ObjectId
  handler : ObjectId
  proxy : ObjectId
  callback : ObjectId

def Identity.link (r : Identity) (_ : Store) (i : ObjectId) : Proxies.Link :=
  if i == r.proxy then .live r.target r.handler else .ordinary

def constructor := 5
def errorProto := 6
def ctorKey := Key.string (ascii "constructor")
def trapKey (setter : Bool) :=
  Key.string (ascii (if setter then "setPrototypeOf" else "getPrototypeOf"))

def initial (optional : Bool) : Store :=
  let error := normalObject.put ctorKey (.data (.object constructor) true false true)
  (((PrototypeChange.start optional).allocate normalObject).2.allocate error).2

def captured (h : Store) : Option Store := do
  let (v,t) ← PrototypeChange.extract h false
  guard (decide (v = .object PrototypeChange.getter))
  return t

def opening (optional : Bool) (op : Operation) :=
  if op = .getter then captured (initial optional) else some (initial optional)

def setup (optional : Bool) (c : Caught) : Option (Identity × Store) := do
  let h ← opening optional c.operation
  -- The named thrower precedes the target literal. An inline handler
  -- is evaluated after the first argument of new Proxy.
  let (x,t) := h.allocate normalObject
  let (y,u) := t.allocate normalObject
  let (fn,target) := if c.named then (x,y) else (y,x)
  let (handler,w) := u.allocate (normalObject.put (trapKey c.setter) (.fresh (.object fn)))
  let (proxy,final) := w.allocate {}
  return (⟨target,handler,proxy,fn⟩,final)

def operand (h : Store) (fresh : Bool) : V × Store :=
  if fresh then PrototypeChange.allocate h normalObject else (.primitive .null,h)

def poisoned (h : Store) : Store := {h with extra := {h.extra with invalid := true}}

def raised (h : Store) : Outcome State α :=
  (.throwValue (.object h.nodes.length),(h.allocate {prototype := some errorProto}).2)

theorem fresh_error (h : Store) :
    h.node h.nodes.length = none ∧
    (raised (α := V) h).2.node h.nodes.length = some {prototype := some errorProto} :=
  ⟨h.allocate_fresh {},h.node_allocate _⟩

end JsProof.Test262.PrototypeBoundary

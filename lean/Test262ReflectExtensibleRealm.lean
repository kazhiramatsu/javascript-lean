import ObjectReflectPrevent
import ObjectPrototypeChangeRules
import Test262ReflectData
import Test262Properties

/-! Fresh ordinary targets and live proxies with private handlers.
A handler has a single own data method. It can make the underlying
target non-extensible before returning a Boolean. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.ReflectExtensible
open Objects
open DescriptorScripts (Store State V normalObject)

structure Handler where
  lock : Bool
  answer : Bool
  deriving Repr, Lean.ToExpr

inductive Claim where
  | discard
  | returned (answer : Bool)
  | typeError
  deriving Repr, Lean.ToExpr

inductive Statement where
  | declare (name : String) (trap : Option Handler)
  | prevent (name : String) (claim : Claim)
  | extensible (name : String) (answer : Bool)
  | defineFails (name : String) (key : Values.Text)
  | changeFails (name : String)
  | has (key : Values.Text) (answer : Bool)
  | absent (key : Values.Text)
  deriving Repr, Lean.ToExpr

structure Live where
  proxy : ObjectId
  target : ObjectId
  handler : ObjectId
  method : ObjectId
  trap : Handler

structure World where
  heap : Store
  links : List Live

-- Object.prototype is node zero. Only the identity of Array.prototype
-- at node one can be observed, as a distinct candidate prototype.
def fresh : World := ⟨(DescriptorScripts.fresh.allocate normalObject).2,[]⟩
def event := Reflection.Trap.event .prevent

def make (w : World) (name : String) (spec : Option Handler) : Option World := do
  guard ((DescriptorScripts.lookup w.heap name).isNone)
  let (target,t) := w.heap.allocate normalObject
  match spec with
  | none => return ⟨DescriptorScripts.bindName t name (.object target),w.links⟩
  | some trap =>
    let (fn,u) := t.allocate normalObject
    let (handler,v) := u.allocate (normalObject.put event (.fresh (.object fn)))
    let (proxy,h) := v.allocate normalObject
    return ⟨DescriptorScripts.bindName h name (.object proxy),
      ⟨proxy,target,handler,fn,trap⟩::w.links⟩

def link (ls : List Live) (_ : Store) (i : ObjectId) : Proxies.Link :=
  match ls.find? (fun x => x.proxy == i) with
  | none => .ordinary
  | some p => .live p.target p.handler

def invalid (h : Store) : Store := {h with extra := {h.extra with invalid := true}}

def method (h : Store) (handler : ObjectId) : Proxies.Method → Outcome State (Option ObjectId)
  | .preventExtensions =>
    match get DescriptorScripts.invoke h handler event (.object handler) h.nodes.length with
    | some (.normal (.object fn),t) => (.normal (some fn),t)
    | _ => (.typeError,invalid h)
  | _ => (.typeError,invalid h)

def trapCall (ls : List Live) (h : Store) (f handler target : ObjectId) : Outcome State Bool :=
  let entry := ls.find? (fun x => x.handler == handler && x.method == f && x.target == target)
  match entry with
  | none => (.typeError,invalid h)
  | some info =>
    if info.trap.lock then
      match Integrity.ordinary.prevent h target with
      | some (.normal true,t) => (.normal info.trap.answer,t)
      | _ => (.typeError,invalid h)
    else (.normal info.trap.answer,h)

def hooks (ls : List Live) : Integrity.Proxy.Hooks State :=
  { base := {Proxies.inert with link := link ls, lookup := method}
    prevent := trapCall ls
    extensible := fun h _ _ _ => (.typeError,invalid h)
    define := fun h _ _ _ _ _ => (.typeError,invalid h) }

def ops (ls : List Live) := Reflection.Prevent.ops ReflectData.ops (hooks ls)

def resolve (w : World) (name : String) : Option ObjectId := do
  let .object i ← DescriptorScripts.lookup w.heap name | none
  return i

def plain (w : World) (name : String) : Option ObjectId := do
  let i ← resolve w name
  guard (decide (link w.links w.heap i = .ordinary))
  return i

end JsProof.Test262.ReflectExtensible

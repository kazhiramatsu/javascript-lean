import Test262ProxyForwardRealm
import Test262CallbackValue

/-!
A trapping inner target and an optional forwarding outer proxy.
Counters and captured receiver bindings reside in the heap. Arithmetic
uses the exact integer Number fragment. Each positional argument is
read back from the trap's real array before the addition.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyForward
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden fn)
open Objects.Proxies
open Assign (indexKey lengthKey)

inductive Source where
  | saved
  | constant (a b sum : Nat)
  | total (construct : Bool) (outer : Entry) (a b : Nat)
  deriving Lean.ToExpr, Repr

structure Program where
  source : Source
  expected : V
  count : Option Nat := none
  saved : Option V := none
  deriving Lean.ToExpr, Repr

def Source.build : Source → Bool
  | .saved => false
  | .constant .. => true
  | .total ctor .. => ctor

def Source.nested : Source → Bool
  | .total .. => true
  | _ => false

def Source.layer : Source → Entry
  | .total _ e .. => e
  | _ => .absent

def Source.args : Source → List V
  | .saved => []
  | .constant a b _ | .total _ _ a b => [num a,num b]

def Source.proxy (src : Source) := if src.nested then outerId else innerId

def Source.subject (src : Source) : V :=
  if src.build then .object (if src.nested then otherId else src.proxy)
  else if src.nested then .object contextId else .undef

structure State where
  count : V := num 0
  capture : V := .undef
  entered : Bool := false
  calledTarget : Bool := false

abbrev Memory := Heap State
abbrev Returned := Outcome State V

def setup (src : Source) : Memory :=
  initial {} (fn functionProto "" 0)
    (.trap (if src.build then "construct" else "apply")) src.layer

def targetCall (src : Source) : BoundForward.Call State := fun h i _ _ => do
  guard (i = targetId)
  let h := {h with extra := {h.extra with calledTarget := true}}
  match src with
  | .total false .. => return (.normal .undef,h)
  | _ =>
    let (error,t) := h.allocate plain
    return (.throwValue (.object error),t)

def targetBuild : BoundForward.Build State := fun h i _ _ => do
  guard (i = targetId)
  let (error,t) := h.allocate plain
  return (.throwValue (.object error),{t with extra := {t.extra with calledTarget := true}})

def unpackArgs (build : Bool) (args : List V) : Option (V × ObjectId) := do
  let [.object target,a,b] := args | none
  guard (target = targetId)
  if build then
    let .object arr := a | none
    return (b,arr)
  let .object arr := b | none
  return (a,arr)

def returned (h : Memory) (v : V) : Returned :=
  let (i,t) := h.allocate (plain.put (key "sum") (.fresh v))
  (.normal (.object i),t)

def trap (src : Source) : BoundForward.Call State := fun h i self args => do
  guard (i = trapId ∧ self = .object handlerId ∧ h.extra.entered = false)
  let (value,id) ← unpackArgs src.build args
  let u := {h with extra := {h.extra with entered := true}}
  match src with
  | .saved => return (.normal (.object resultId),u)
  | .constant _ _ sum => return returned u (num sum)
  | .total build .. =>
    let n ← CallbackScripts.add u.extra.count (num 1)
    let t := {u with extra := {u.extra with count := n,capture := value}}
    let a ← getThrough t id (indexKey 0)
    let b ← getThrough t id (indexKey 1)
    let total ← CallbackScripts.add a b
    if build then return returned t total
    return (.normal total,t)

def machine (src : Source) := invokes (targetCall src) targetBuild (trap src)

def enabled : Forward.Enabled State := fun _ i =>
  decide (i = innerId ∨ i = outerId ∨ i = otherId)

def beginCall (src : Source) : Memory :=
  let h := setup src
  if src.build && src.nested then (Forward.listSite h arrayProto src.args).2 else h

def run (src : Source) : Option Returned := do
  let h := beginCall src
  let f := src.proxy
  let m := machine src
  if src.build then
    if src.nested then
      let id := (Forward.listSite (setup src) arrayProto src.args).1
      return ← Reflection.Construct.run enabled (ArrayCallback.Dense.base inert)
        src.args.length (Forward.construct m 3) h (.object f) (.object id) (some src.subject)
    return ← (Forward.construct m 3 h f src.args f).map (Outcome.map Objects.Value.object)
  guard ((← getThrough h f (key "call")) = .object callId)
  FunctionDispatch.run enabled (fun _ _ => none) (Forward.call m 3)
    h src.subject (.call src.args) (.object f)

def project (src : Source) (v : V) (h : Memory) : Option V := do
  if src.build then
    let .object id := v | none
    getThrough h id (key "sum")
  else return v

def agrees (p : Program) (actual : V) (h : Memory) : Bool :=
  Properties.same actual p.expected && h.extra.entered && !h.extra.calledTarget &&
    (p.count.all fun n => Properties.same h.extra.count (num n)) &&
    (p.saved.all fun v => Properties.same h.extra.capture v)
end JsProof.Test262.ProxyForward

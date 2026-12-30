import Test262RegExpFlagViewsSession
import ObjectRegExpFlagsThrough

/-! Borrowed accessors distinguish primitives, data records and a
closed constant-get Proxy. The handler lookup is repeated on each
trap. Proxy [[Get]] validates the post-call target descriptor. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.RegExpFlagViews
open Objects
open Values (Text Datum)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpFlags (Flag)
open RegExpInventory (Target extract Extracted extracted)
open StringFlags (prototype reading)
open RegExpMatch (Lookup resolve Resolved resolved)
open RegExpIterator (globalId functionPrototype callId)
open PrimitiveHome (key)

abbrev Fields := List (Flag × Datum)
inductive Arg where
  | primitive (d : Datum)
  | plain (fields : Fields)
  | parent (fields : Fields)
  | proxy (yes : Bool)
  deriving Lean.ToExpr

def data (xs : Fields) := proto 0 (xs.map fun p => (p.1.key,.fresh (.primitive p.2)))

structure Trap where
  target : ObjectId
  fn : ObjectId
  owner : ObjectId
  wrapper : ObjectId
  yes : Bool

def Trap.path (x : Trap) : Lookup := ⟨x.owner,key "get",.object x.fn⟩

def Trap.hooks (x : Trap) : Proxies.Hooks State :=
  {Proxies.inert with
    link := fun _ i => if i = x.wrapper then .live x.target x.owner else .ordinary
    lookup := fun h handler method =>
      if handler = x.owner ∧ method = .read ∧ x.path.check h = true
      then (.normal (some x.fn),h) else (.typeError,h)
    read := fun h f handler target _ receiver =>
      if f = x.fn ∧ handler = x.owner ∧ target = x.target ∧ receiver = .object x.wrapper
      then (.normal (.primitive (.flag x.yes)),h) else (.typeError,h)}

def Trap.read (x : Trap) : RegExpFlags.Through.Reader State :=
  Proxies.get x.hooks StringScripts.getter

theorem validated {x : Trap} (k : Key) (method : x.path.check h = true)
    (empty : h.node x.target = some (proto 0)) (distinct : x.target ≠ x.wrapper) :
    x.path.Read h ∧ x.read h x.wrapper k (.object x.wrapper) =
      some (.normal (.primitive (.flag x.yes)),h) := by
  refine ⟨Lookup.read method,?_⟩
  have live : x.hooks.link h x.wrapper = .live x.target x.owner :=
    ite_eq_left rfl
  have base : x.hooks.link h x.target = .ordinary := ite_eq_right distinct
  have chosen : x.hooks.lookup h x.owner .read = (.normal (some x.fn),h) :=
    ite_eq_left (show x.owner = x.owner ∧ Proxies.Method.read = .read ∧
      x.path.check h = true from ⟨rfl,rfl,method⟩)
  have reply : x.hooks.read h x.fn x.owner x.target k (.object x.wrapper) =
      (.normal (.primitive (.flag x.yes)),h) :=
    ite_eq_left (show x.fn = x.fn ∧ x.owner = x.owner ∧ x.target = x.target ∧
      Objects.Value.object x.wrapper = .object x.wrapper from ⟨rfl,rfl,rfl,rfl⟩)
  rw [Trap.read,Proxies.get,Proxies.trapped_after_lookup live base chosen,reply,
    Proxies.validate_normal empty]
  rfl

structure Packet where
  self : Objects.Value
  heap : World
  trap : Option Trap := none

def proxy (h : World) (yes : Bool) : Packet :=
  let (target,t) := h.allocate (proto 0)
  let (fn,u) := t.allocate (proto functionPrototype)
  let (handler,v) := u.allocate (proto 0 [(key "get",.fresh (.object fn))])
  let (i,w) := v.allocate {}
  ⟨.object i,w,some ⟨target,fn,handler,i,yes⟩⟩

def plain (h : World) (o : Object) : Packet :=
  let (i,u) := h.allocate o
  ⟨.object i,u,none⟩

def build (h : World) : Arg → Packet
  | .primitive d => ⟨.primitive d,h,none⟩
  | .plain xs => plain h (data xs)
  | .parent xs =>
    let (i,t) := h.allocate (data xs)
    plain t (proto i)
  | .proxy b => proxy h b

def trapReady (h : World) (p : Packet) :=
  match p.trap with
  | none => true
  | some x =>
      proxyName.check h && x.path.check p.heap &&
        decide (p.self = Objects.Value.object x.wrapper ∧ x.target ≠ x.wrapper ∧
          p.heap.node x.target = some (proto 0))

def TrapReady (h : World) (p : Packet) :=
  ∀ x, p.trap = some x → proxyName.Read h ∧ p.self = Objects.Value.object x.wrapper ∧
    x.path.Read p.heap ∧ ∀ k, x.read p.heap x.wrapper k (.object x.wrapper) =
      some (.normal (.primitive (.flag x.yes)),p.heap)

theorem checked (ok : trapReady h p = true) : TrapReady h p := by
  intro x trap
  rw [trapReady,trap] at ok
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨c,d⟩ := Bool.and_eq_true_iff.mp a
  obtain ⟨e,f,g⟩ := of_decide_eq_true b
  exact ⟨Lookup.read c,e,Lookup.read d,fun k => (validated k d g f).2⟩

end JsProof.Test262.RegExpFlagViews

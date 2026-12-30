import Test262RegExpSearchTraceVars

/-! ECMA-262 (2025) §10.5.8. Allocate the target and the handler
before the proxy. The get trap appends to the live global log and then
performs the ordinary target read. The proxy dispatch performs the
post-trap target invariant check. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 31000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpSearchTrace
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto getter)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpTemplate (text)
open RegExpIterator (globalId functionPrototype)
open RegExpSymbolCall (binding)
open RegExpCartesian (loadText loaded)
open PrimitiveHome (key)
open RegExpLiveCursor (place Placed placed)
open RegExpCursorStore (number declare Declared declared)
open RegExpExec (lastKey execKey)
open RegExpUnit (indexKey)

def target (x : Number) := proto 0 [(indexKey,.fresh (numeric x))]
def handler (i : ObjectId) := proto 0 [(key "get",.fresh (.object (i+2)))]
def allocate (h : World) (x : Number) :=
  {h with nodes := h.nodes ++ [target x,handler h.nodes.length,fn,proto 0]}

def factory (p : Header) (h : World) (x : Option Number) :
    Option (Option ObjectId × World) :=
  match x with
  | none => some (none,h)
  | some v => do
      guard <| resolve h [global p.names.factory factoryId,proxyCtor]
      return (some h.nodes.length,allocate h v)

inductive Constructed (p : Header) (h : World) :
    Option Number → Option ObjectId → World → Prop where
  | miss : Constructed p h none none h
  | hit : Resolved h [global p.names.factory factoryId,proxyCtor] →
      Constructed p h (some v) (some h.nodes.length) (allocate h v)

theorem constructed (ok : factory p h x = some (base,t)) : Constructed p h x base t := by
  cases x with
  | none => cases ok;exact .miss
  | some v =>
    obtain ⟨_,a,b⟩ := Assign.bind_some_iff.mp ok
    cases b
    exact .hit (resolved (GeneratorMeta.guarded a))

def result : Option ObjectId → Objects.Value
  | none => .primitive .null
  | some i => .object (i+3)

def index : Text := [105,110,100,101,120]
theorem index_key : Key.string index = indexKey := rfl

def trap (p : Header) (h : World) (i : ObjectId) : Option (Objects.Value × World) := do
  let message ← plus p.left [index,p.right]
  let t ← record h p.names.log message
  StringMutation.read t i indexKey

def Trapped (p : Header) (h : World) (i : ObjectId) (v : Objects.Value) (u : World) :=
  ∃ message t, Added p.left [index,p.right] message ∧ Recorded h p.names.log message t ∧
    Get getter t i indexKey (.object i) 3 (.normal v,u)

theorem trapped (ok : trap p h i = some (v,u)) : Trapped p h i v u := by
  obtain ⟨_,a,b⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,c,d⟩ := Assign.bind_some_iff.mp b
  exact ⟨_,_,added a,recorded c,StringMutation.read_iff.mp d⟩

-- Abrupt sentinels outside the supported callback domain cannot lead
-- to a verified script. No claim about the exception class is made.
def invoke (h : World) : Option (Objects.Value × World) → Outcome State Objects.Value
  | none => (.typeError,h)
  | some (v,t) => (.normal v,t)

theorem invoked {a : Option (Objects.Value × World)} (ok : invoke h a = (.normal v,t)) :
    a = some (v,t) := by
  cases a with
  | none => cases ok
  | some pair => cases pair;cases ok;rfl

def hooks (p : Header) (base : Option ObjectId) : Proxies.Hooks State :=
  { Proxies.inert with
    link := fun _ j =>
      match base with
      | some i => if j = i+3 then .live i (i+1) else .ordinary
      | none => .ordinary
    lookup := fun h j method =>
      if method = .read ∧ resolve h [⟨j,key "get",.object (j+1)⟩] = true then
        (.normal (some (j+1)),h)
      else (.typeError,h)
    read := fun h f j i k recv =>
      if j = i+1 ∧ f = i+2 ∧ k = indexKey ∧ recv = .object (i+3) then
        invoke h (trap p h i)
      else (.typeError,h) }

theorem proxy_live (p : Header) (i : ObjectId) (h : World) :
    (hooks p (some i)).link h (i+3) = .live i (i+1) :=
  ite_eq_left rfl

theorem dispatched (ok : (hooks p base).read h f j i k recv = (.normal v,t)) :
    j = i+1 ∧ f = i+2 ∧ k = indexKey ∧ recv = .object (i+3) ∧ Trapped p h i v t := by
  unfold hooks at ok
  dsimp only at ok
  split at ok
  next a => exact ⟨a.1,a.2.1,a.2.2.1,a.2.2.2,trapped (invoked ok)⟩
  next => cases ok

end JsProof.Test262.RegExpSearchTrace

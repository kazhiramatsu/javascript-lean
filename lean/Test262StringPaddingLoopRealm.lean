import ObjectStringPaddingLoop
import Test262StringBuildLibrary
import Test262StringCallArgument
import ObjectProxyDispatch

/-! A fresh projected String prototype. Only the borrowed receiver
uses a Proxy. Its target is empty. A live get trap returns undefined
for @@toPrimitive and toString and a new arrow for valueOf. All other
keys reach the abrupt branch. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
namespace JsProof.Test262.StringPaddingLoop
open Objects
open Objects.Strings.Build
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open Values (Datum Text Number)

def fn (side : Side) : ObjectId :=
  match side with | .start => 23 | .finish => 24

def name (side : Side) := (Method.padding side).name

def methodObject : Object :=
  proto 25 [(Assign.lengthKey,.data (FillLoop.number 1) false false true)]

def initial : World :=
  let root := StringScripts.boxPrototype 13
    [(key "padStart",BoxedBrand.link 23),(key "padEnd",BoxedBrand.link 24)]
  let h := StringScripts.initial.setNode 13 root
  {h with nodes := h.nodes ++ [methodObject,methodObject,
    proto 0 [(key "call",BoxedBrand.link 26)],proto 25]}

def Available (side : Side) :=
  StringBuild.Listed (.padding side) ∧
  Get getter initial 13 (key (name side)) (.object 13) 2 (.normal (.object (fn side)),initial) ∧
  Get getter initial (fn side) (key "call") (.object (fn side)) 2 (.normal (.object 26),initial) ∧
  Get getter initial (fn side) Assign.lengthKey (.object (fn side)) 2
    (.normal (FillLoop.number 1),initial)

theorem available (side : Side) : Available side := by
  cases side <;> exact ⟨StringBuild.specified _,get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl⟩

def proxied : World :=
  {initial with nodes := initial.nodes ++ [proto 0,proto 25,
    proto 0 [(key "get",.fresh (.object 28))],{}]}

structure Trap where
  returned : Nat
  failure : Text
  deriving Repr, Lean.ToExpr

def mark (h : World) (label : String) :=
  {h with extra.ticks := label :: h.extra.ticks}

def arrow (cfg : Trap) (h : World) : Objects.Value × World :=
  let (i,t) := h.allocate (proto 25)
  let body : StringScripts.Body := ⟨none,.give (.atom (.datum (.number (.ofNat cfg.returned))))⟩
  (.object i,{t with extra.bodies := (i,body)::t.extra.bodies})

def readTrap (cfg : Trap) (h : World) (k : Key) : Outcome State Objects.Value :=
  if k = StringScripts.primitiveKey then (.normal .undef,mark h "symbol")
  else if k = Conversion.toStringKey then (.normal .undef,mark h "text")
  else if k = Conversion.valueOfKey then
    let (f,t) := arrow cfg (mark h "value")
    (.normal f,t)
  else (.throwValue (.primitive (.text cfg.failure)),mark h "fallback")

def choose (h : World) (handler : ObjectId) : Outcome State (Option ObjectId) :=
  match StringScripts.lookup h handler (key "get") with
  | some (.normal (.object 28),t) => (.normal (some 28),t)
  | _ => (.typeError,h)

def hooks (cfg : Trap) : Proxies.Hooks State :=
  {Proxies.inert with
    link := fun _ i => if i = 30 then .live 27 29 else .ordinary
    lookup := fun h handler _ => choose h handler
    read := fun h f handler target k receiver =>
      if f = 28 ∧ handler = 29 ∧ target = 27 ∧ receiver = .object 30 then
        readTrap cfg h k
      else (.typeError,h)}

def trapOps (cfg : Trap) : Strings.Ops State :=
  {StringCalls.ops with
    conversion.get := fun h i k => Proxies.get (hooks cfg) getter h i k (.object i)}

theorem selected :
    Get getter proxied 29 (key "get") (.object 29) 3 (.normal (.object 28),proxied) ∧
    choose proxied 29 = (.normal (some 28),proxied) ∧ proxied.node 27 = some (proto 0) :=
  ⟨get_iff.mpr rfl,rfl,rfl⟩

def after (cfg : Trap) := arrow cfg (mark (mark (mark proxied "symbol") "text") "value")

theorem ordered (cfg : Trap) :
    Conversion.Exotic.Converts (trapOps cfg).conversion (trapOps cfg).toPrimitive
      proxied (some .string) (.object 30)
      (.normal (FillLoop.number cfg.returned),(after cfg).2) ∧
    (after cfg).2.extra.ticks = ["value","text","symbol"] ∧
    (after cfg).1 = .object 31 :=
  ⟨Conversion.Exotic.run_iff.mp rfl,rfl,rfl⟩

theorem abrupt (cfg : Trap) :
    Proxies.get (hooks cfg) getter proxied 30 (key "other") (.object 30) =
      some (.throwValue (.primitive (.text cfg.failure)),mark proxied "fallback") := rfl

end JsProof.Test262.StringPaddingLoop

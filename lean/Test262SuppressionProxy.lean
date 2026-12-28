import Test262SuppressionOrderRead

/-! The get trap captures either a global reference or the current loop binding. Lookup, call, invariant checking, prototype selection and allocation are distinct steps of Reflect.construct. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.Suppression
open Objects
open GeneratorMeta (V key ascii num flag str)
open ResourceStack (Family load Reads load_iff plain native fixed makeFunction callable marker gate)
open ResourcePromise (World)

open ConstructorRealm (protoKey)
open ResourceNewTarget (allocateCtor write)

inductive Capture where
  | named (n : String)
  | lexical (v : V)
  deriving Repr, Lean.ToExpr

def Capture.read (h : World) : Capture → Option V
  | .named n => Suppression.read h 2 n
  | .lexical v => some v

structure Trap where
  target : ObjectId
  handler : ObjectId
  method : ObjectId
  proxy : ObjectId
  captured : Capture

def Trap.lookup (p : Trap) (h : World) (obj : ObjectId) (kind : Proxies.Method) :
    Outcome Slots (Option ObjectId) :=
  if obj = p.handler ∧ kind = .read ∧ read h obj "get" = some (.object p.method) ∧
      callable h p.method = true then (.normal (some p.method),h)
  else (.typeError,h)

def Trap.apply (p : Trap) (h : World) (f self target : ObjectId) (k : Key) (recv : V) :
    Outcome Slots V :=
  if f = p.method ∧ self = p.handler ∧ target = p.target ∧ recv = .object p.proxy then
    if k = protoKey then
      match p.captured.read h with
      | some v => (.normal v,h)
      | none => (.typeError,h)
    else (Objects.get calls h target k (.object target) h.nodes.length).getD (.typeError,h)
  else (.typeError,h)

def Trap.hooks (p : Trap) : Proxies.Hooks Slots :=
  {Proxies.inert with
    link := fun _ i => if i = p.proxy then .live p.target p.handler else .ordinary
    lookup := p.lookup
    read := p.apply}

def Trap.ops (p : Trap) (h : World) : Ops :=
  let base := ordinary h
  let realm (i : ObjectId) :=
    if i = p.proxy ∧ p.target ≠ p.proxy then some ResourceNewTarget.localRealm else none
  {base with proxies := p.hooks, target := {base.target with realm := realm}}

/-- Use the ordinary target descriptor even when the trap returns
a primitive. Only the later constructor step can apply a fallback. -/
theorem trapped {p : Trap} {h : World} {o v}
    (distinct : p.target ≠ p.proxy) (node : h.node p.target = some o)
    (get : read h p.handler "get" = some (.object p.method))
    (fn : callable h p.method = true) (selected : p.captured.read h = some v) :
    Proxies.get p.hooks calls h p.proxy protoKey (.object p.proxy) =
      Proxies.checked (Proxies.honorsRead v (o.own protoKey)) h v := by
  apply Proxies.read_normal (t := p.target) (handler := p.handler)
    (h' := h) (f := p.method) _ _ _ _ node
  · simp [Trap.hooks]
  · simp [Trap.hooks,distinct]
  · change p.lookup h _ _ = _
    simp [Trap.lookup,get,fn]
  · change p.apply h _ _ _ _ _ = _
    simp [Trap.apply,selected]

def makeTrap (h : World) (target : ObjectId) (capture : Capture) : Option (Trap × World) := do
  expect h 2 "Proxy" (.object 46)
  guard (callable h target)
  let (handler,u) := h.allocate plain
  let (method,t) := makeFunction false u
  let t := t.setNode handler (plain.put (key "get") (.fresh (.object method)))
  let (proxy,t) := makeFunction false t
  return (⟨target,handler,method,proxy,capture⟩,t)

def reflect (h : World) : Option Unit := do
  expect h 2 "Reflect" (.object 28)
  expect h 28 "construct" (.object 29)
  expect h 2 "SuppressedError" (.object 38)

def bound (p : Trap) (t : World) : Option String → Option Unit
  | some x => expect t 2 x (.object p.proxy)
  | none => some ()

def callTrap (p : Trap) (name : Option String) (h : World) : Option (ObjectId × World) := do
  reflect h
  let (args,t) := h.allocate (Arrays.build (some 31) 0 [])
  bound p t name
  guard (callable t p.proxy)
  expect t args "length" (num 0)
  create (p.ops t) (some p.proxy) {} t

theorem applied {p name h i t} (ok : callTrap p name h = some (i,t)) :
    ∃ u, Suppressed.Constructed (p.ops u) (some p.proxy) {} u (.normal i,t) ∧
      u = (h.allocate (Arrays.build (some 31) 0 [])).2 := by
  obtain ⟨⟨⟩,_,r⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨⟩,_,r⟩ := Assign.bind_some_iff.mp r
  obtain ⟨⟨⟩,_,r⟩ := Assign.bind_some_iff.mp r
  obtain ⟨⟨⟩,_,r⟩ := Assign.bind_some_iff.mp r
  exact ⟨_,(created r).2,rfl⟩

def custom (h : World) (provided asserted : Nat) : Option World := do
  let h ← ResourceStack.declare ["custom","newt","obj"] h
  let (c,t) := h.allocate (plain.put (key "x") (.fresh (num provided)))
  let t ← bindVar t "custom" (.object c)
  let (fn,t) := allocateCtor t 1 0 true
  let (p,t) ← makeTrap t fn (.named "custom")
  let t ← bindVar t "newt" (.object p.proxy)
  let (i,t) ← callTrap p (some "newt") t
  let t ← bindVar t "obj" (.object i)
  let v ← ResourceConstruct.parent .sync t i
  expect t 2 "custom" v
  expect t 2 "obj" (.object i)
  expect t i "x" (num asserted)
  return t

end JsProof.Test262.Suppression

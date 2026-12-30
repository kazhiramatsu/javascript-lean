import Test262ErmFlow

/-!
Promise.withResolvers in the native realm. Keep the promise object distinct from the slot in the Promise machine.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmDiscard
open JsProof.Test262.Runtime (Tokens Lexeme)
open JsProof.Objects
open JsProof.Values (Text)
open ResourceStack (Family)
open GeneratorMeta (V key num flag ascii str)
open ResourcePromise (World)
open ResourceEffect (Frame)

open ResourceQueue (Task State promise settle subscribe thenDo)
open ResourceStack (load gate Reads load_iff)
open ResourceEffect (Env resolve)
open ResourcePromise (success)
open ResourceEffect.Jobs (Machine waitFor unpack pack pop)
open Resources (Cursor Invocation)
open ErmState (fire returned)
open ResourceEffect (callback)
open UsingRun (Ticket Saved)
open ResourceEffect (hooks)
open ErmOrder (Method)


open ErmFlow (acquire registered)
open ResourceStack (plain makeFunction native callable)
open ResourceEffect.Jobs (invoke ready react)

abbrev lex := ErmFlow.lex

structure Program where
  stack : Nat
  block : Nat
  expected : List Nat
  deriving Repr, Lean.ToExpr

def Pending (i : ObjectId) (h : World) : Prop :=
  ResourcePromise.receipt i h = some (.pending [])
instance (i : ObjectId) (h : World) : Decidable (Pending i h) := by
  unfold Pending
  cases ResourcePromise.receipt i h with
  | none => exact .isFalse (by intro bad; cases bad)
  | some p =>
    cases p with
    | settled => exact .isFalse (by intro bad; cases bad)
    | pending ks =>
      cases ks with
      | nil => exact .isTrue rfl
      | cons => exact .isFalse (by intro bad; cases bad)

/-- The dedicated method is a fresh callable on the native Promise constructor. -/
def install : Option (ObjectId × World) := do
  let (factory,h) := makeFunction false ErmOrder.root.2.world
  let o ← h.node 18
  pure (factory,h.setNode 18 (o.put (key "withResolvers") (native factory)))

def setup : Option (ObjectId × Frame) := do
  let (factory,h) ← install
  let g ← ErmLocal.runLocal .async ["disposed","x","stack","neverResolves"]
    [.variableDef "disposed" .array] h
  let (id,t) := promise {world := g.heap}
  guard (id = 1)
  let f ← ResourceEffect.run [ErmLocal.stack .async] {g with heap := t.world}
  pure (factory,f)

structure Capability where
  held : ObjectId
  resolve : ObjectId
  reject : ObjectId

def Capability.object (c : Capability) : Object :=
  ((plain.put (key "promise") (.fresh (.object c.held))).put
    (key "resolve") (.fresh (.object c.resolve))).put (key "reject") (.fresh (.object c.reject))

/-- The captured resolving functions never escape the discarded record.
    Only their distinct callable identities are observable here. -/
def capability (h : World) : Capability × ObjectId × World :=
  let (i,u) := ResourcePromise.fresh 11 h
  let (r,t) := makeFunction false u
  let (e,s) := makeFunction false t
  let c : Capability := ⟨i,r,e⟩
  (c,s.allocate c.object)

def Created (c : Capability) (j : ObjectId) (h : World) : Prop :=
  h.node j = some c.object ∧ c.resolve ≠ c.reject ∧
  callable h c.resolve = true ∧ callable h c.reject = true ∧ Pending c.held h

instance (c : Capability) (j : ObjectId) (h : World) : Decidable (Created c j h) := by
  unfold Created
  infer_instance

def bind (factory : ObjectId) (f : Frame) : Option (ObjectId × Frame) := do
  guard (load .async f.heap 2 "Promise" = some (.object 18))
  guard (load .async f.heap 18 "withResolvers" = some (.object factory))
  guard (callable f.heap factory)
  let (c,j,h) := capability f.heap
  guard (Created c j h)
  let .object i ← load .async h j "promise" | none
  guard (i = c.held)
  let t ← ResourceEffect.assign {f with heap := h} "neverResolves" (.object i)
  pure (i,t)

structure Bound (factory : ObjectId) (f : Frame) (i : ObjectId) (t : Frame) : Prop where
  global : Reads .async f.heap 2 "Promise" (.object 18)
  method : Reads .async f.heap 18 "withResolvers" (.object factory)
  native : callable f.heap factory = true
  result : ∃ c j h, capability f.heap = (c,j,h) ∧ Created c j h ∧
    Reads .async h j "promise" (.object i) ∧ i = c.held ∧
    ResourceEffect.assign {f with heap := h} "neverResolves" (.object i) = some t

theorem bound {factory f i t} (ok : bind factory f = some (i,t)) : Bound factory f i t := by
  obtain ⟨_,ctor,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,read,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,fn,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,made,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨v,prop,rest⟩ := Assign.bind_some_iff.mp rest
  cases v <;> try cases rest; done
  obtain ⟨_,same,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨u,assigned,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  exact ⟨load_iff.mp (gate.mp ctor),load_iff.mp (gate.mp read),gate.mp fn,_,_,_,rfl,
    gate.mp made,load_iff.mp prop,gate.mp same,assigned⟩

end JsProof.Test262.ErmDiscard

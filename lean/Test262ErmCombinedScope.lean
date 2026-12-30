import Test262ErmCombinedWalk

/-!
Scope entry and successful release of a prior completion. The last push of a block precedes disposal. Function declarations register in order and unwind in reverse.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmCombined
open JsProof.Test262.Runtime (Tokens Lexeme)
open JsProof.Objects
open JsProof.Values (Text)
open ResourceStack (Family load gate Reads load_iff)
open GeneratorMeta (V key num flag ascii str)
open ResourcePromise (World)
open ResourceEffect (Frame Env resolve hooks)
open ErmOrder (Method)
open ErmLocal (runLocal local_trace stack useName)

open ErmFlow (acquire Registered registered)
open ResourceEffect (callback ref)
open UsingRun (Ticket)
open ErmLoop (Header Atom)
open ErmSync (log compare)


structure Adjacent where
  method : Method
  pushed : Nat
  expected : List Nat
  deriving Repr, Lean.ToExpr

structure Pair where
  x : Method
  y : Method
  expected : List Nat
  deriving Repr, Lean.ToExpr

structure Static where
  method : Method
  expected : List Nat
  deriving Repr, Lean.ToExpr

structure Without where
  value : Nat
  unreachable : Nat
  deriving Repr, Lean.ToExpr

structure Program where
  block : Adjacent
  counting : ErmLoop.Program
  keys : ErmLoop.Program
  elements : ErmLoop.Program
  body : Pair
  generator : Adjacent
  staticBody : Static
  base : Adjacent
  absent : Without
  deriving Repr, Lean.ToExpr

def release (env : Env) (xs : List Ticket) (v : V) (h : World) : Option World := do
  let (.ok w,t) ← UsingRun.dispose env .sync xs (.ok v) h | none
  guard (v = w)
  pure t

structure Released (env : Env) (xs : List Ticket) (v : V) (h t : World) : Prop where
  calls : UsingRun.Disposed env .sync xs (.ok v) h (xs.map Ticket.call) (.ok v,t)
  effects : Resources.Drained 39 (ResourceEffect.sync env) (xs.map Ticket.entry) (.ok v) h (.ok v,t)

theorem released {env xs v h t} (ok : release env xs v h = some t) :
    Released env xs v h t := by
  obtain ⟨⟨r,u⟩,close,rest⟩ := Assign.bind_some_iff.mp ok
  cases r with
  | error => cases rest
  | ok w =>
    obtain ⟨_,same,last⟩ := Assign.bind_some_iff.mp rest
    cases last
    cases gate.mp same
    have calls := UsingRun.disposed close
    exact ⟨calls,calls.synchronous rfl⟩

def start (n : List String) (h : World) :=
  runLocal .sync ("disposed" :: n) [log] h

def block (p : Adjacent) (h : World) : Option World := do
  let f ← start ["x"] h
  let (x,u) ← acquire f "x" .sync (ErmFlow.literal .sync p.method)
  let (v,t) ← ResourceEffect.Log.run u.env u.heap "disposed" (some (num p.pushed))
  let a ← release u.env [x] v t
  compare u.env a p.expected

def Block (p : Adjacent) (h t : World) : Prop :=
  ∃ f x u v a b, start ["x"] h = some f ∧
    Registered f "x" .sync (ErmFlow.literal .sync p.method) x u ∧
    ResourceEffect.Log.run u.env u.heap "disposed" (some (num p.pushed)) = some (v,a) ∧
    Released u.env [x] v a b ∧ compare u.env b p.expected = some t

theorem blocked {p h t} (ok : block p h = some t) : Block p h t := by
  obtain ⟨f,init,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨x,u⟩,reg,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨v,a⟩,push,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨b,close,last⟩ := Assign.bind_some_iff.mp rest
  exact ⟨f,x,u,v,a,b,init,registered reg,push,released close,last⟩

def body (p : Pair) (h : World) : Option World := do
  let f ← start ["x","y"] h
  let (x,u) ← acquire f "x" .sync (ErmFlow.literal .sync p.x)
  let (y,t) ← acquire u "y" .sync (ErmFlow.literal .sync p.y)
  let a ← release t.env [y,x] .undef t.heap
  compare t.env a p.expected

def Body (p : Pair) (h t : World) : Prop :=
  ∃ f x u y a b, start ["x","y"] h = some f ∧
    Registered f "x" .sync (ErmFlow.literal .sync p.x) x u ∧
    Registered u "y" .sync (ErmFlow.literal .sync p.y) y a ∧
    Released a.env [y,x] .undef a.heap b ∧ compare a.env b p.expected = some t

theorem called {p h t} (ok : body p h = some t) : Body p h t := by
  obtain ⟨f,init,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨x,u⟩,one,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨y,a⟩,two,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨b,close,last⟩ := Assign.bind_some_iff.mp rest
  exact ⟨f,x,u,y,a,b,init,registered one,registered two,released close,last⟩

def cycle (p : ErmLoop.Program) (h : World) : Option World := do
  let f ← start ["i"] h
  let t ← traverse f.env f.heap p.header
  let (n,u) ← ResourceEffect.Log.run f.env t "disposed" (some p.afterLoop.value)
  guard (n = num p.expected.length)
  let z ← ResourceEffect.compare ⟨f.env,u⟩ false "disposed" (ErmLoop.observations p)
  pure z.heap

def Traversal (p : ErmLoop.Program) (h t : World) : Prop :=
  ∃ f a b c, start ["i"] h = some f ∧ Traversed f.env f.heap p.header a ∧
    ResourceEffect.Log.run f.env a "disposed" (some p.afterLoop.value) = some (num p.expected.length,b) ∧
    ResourceEffect.compare ⟨f.env,b⟩ false "disposed" (ErmLoop.observations p) = some c ∧ t = c.heap

theorem cycled {p h t} (ok : cycle p h = some t) : Traversal p h t := by
  obtain ⟨f,init,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨a,loop,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨n,b⟩,write,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,len,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨z,cmp,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  rw [gate.mp len] at write
  exact ⟨f,a,b,z,init,traversed loop,write,cmp,rfl⟩

end JsProof.Test262.ErmCombined

import Test262ErmCombinedIteration

/-!
The test, update and iterator drivers surround synchronous callbacks. Every iteration body includes the matching disposal before the next comparison or retrieval.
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

def count (env : Env) (h : World) (i : Nat) (more : Bool) :=
  ErmLoop.count env (ErmLoop.store {world := h}) i more

theorem counted {env h i more} (ok : count env h i more = some ()) :
    Reads env.family h env.scope "i" (num i) ∧ (Values.Number.ofNat i).lt (.ofNat 3) = more :=
  ErmLoop.counted ok

def update (env : Env) (t : World) := ResourceEffect.increment env t env.scope "i"

def loop (env : Env) : List Nat → World → Option World
  | [],h => do
    count env h 3 false
    pure h
  | i :: ns,h => do
    count env h i true
    let t ← step env (num i) h
    let u ← update env t
    loop env ns u

inductive Counted (env : Env) : List Nat → World → World → Prop where
  | stop : count env h 3 false = some () → Counted env [] h h
  | next : count env h i true = some () → IterationStep env (num i) h t →
      update env t = some u → Counted env ns u z → Counted env (i::ns) h z

theorem progression {env ns h z} (ok : loop env ns h = some z) : Counted env ns h z := by
  induction ns generalizing h with
  | nil =>
    rw [loop] at ok
    obtain ⟨⟨⟩,stop,last⟩ := Assign.bind_some_iff.mp ok
    cases last
    exact .stop stop
  | cons i ns ih =>
    rw [loop] at ok
    obtain ⟨⟨⟩,more,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨t,body,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨u,add,last⟩ := Assign.bind_some_iff.mp rest
    exact .next more (iterated body) add (ih last)

def input (h : World) : Option (ObjectId × World) := do
  let (.object i,u) ← ResourceEffect.makeArray h [num 0,num 1] | none
  pure (i,u)

def emit (env : Env) (k : Text) := step env (.primitive (.text k))

def enumerate (env : Env) (h : World) : Option World := do
  let (i,u) ← input h
  let (xs,t) ← ForIn.run (emit env) 32 u (ForIn.start i)
  guard (xs = [[48],[49]])
  pure t

abbrev layout := ErmLoop.layout

def iterate (env : Env) (h : World) : Option World := do
  let (i,u) ← input h
  let t ← Iteration.ArrayBody.drain layout (step env) [num 0,num 1] (Iteration.Indexed.start u i .value)
  pure t.heap

def traverse (env : Env) (h : World) : Header → Option World
  | .keys => enumerate env h
  | .values => iterate env h
  | .counter => do
    let f ← ResourceEffect.assign ⟨env,h⟩ "i" (num 0)
    loop env [0,1,2] (f.heap)

inductive Traversed (env : Env) (h : World) : Header → World → Prop where
  | keys : input h = some (i,u) →
      ForIn.Walk (emit env) u (ForIn.start i) [[48],[49]] t → Traversed env h .keys t
  | values {z : Iteration.Indexed.World (Resources.Slots ResourcePromise.Data)} : input h = some (i,u) →
      Iteration.ArrayBody.Walk layout (step env) [num 0,num 1] (Iteration.Indexed.start u i .value) z →
      z.cursor.source = none → Traversed env h .values z.heap
  | counter : ResourceEffect.assign ⟨env,h⟩ "i" (num 0) = some f →
      Counted env [0,1,2] (f.heap) t →
      Traversed env h .counter t

theorem traversed {env h k z} (ok : traverse env h k = some z) : Traversed env h k z := by
  cases k with
  | keys =>
    rw [traverse,enumerate] at ok
    obtain ⟨⟨i,u⟩,fresh,rest⟩ := (Assign.bind_some_iff (x := input h)).mp ok
    obtain ⟨⟨ks,t⟩,walk,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,keys,last⟩ := Assign.bind_some_iff.mp rest
    cases last
    have same := gate.mp keys
    subst ks
    exact .keys fresh (ForIn.sound walk)
  | values =>
    rw [traverse,iterate] at ok
    obtain ⟨⟨i,u⟩,fresh,rest⟩ := (Assign.bind_some_iff (x := input h)).mp ok
    obtain ⟨t,drained,last⟩ := Assign.bind_some_iff.mp rest
    cases last
    have walk := Iteration.ArrayBody.drained drained
    exact .values fresh walk walk.exhausted
  | counter =>
    obtain ⟨f,init,rest⟩ := Assign.bind_some_iff.mp ok
    exact .counter init (progression rest)

end JsProof.Test262.ErmCombined

import Test262ErmLoopIteration
import ObjectForInWalk
import ObjectArrayIteratorBody

/-!
Normal iteration. Integer index names are emitted by the host-independent for-in cursor and prototype walk. The array iterator reads done and value each time. There are no competing enumerable writes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmLoop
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


open ErmFlow (acquire Registered registered)
open ResourceEffect (lookup ref)

open JsProof.Values (Number)

def count (env : Env) (h : Heap) (i : Nat) (more : Bool) : Option Unit := do
  let .primitive (.number n) ← ResourceEffect.lookup env (resume h).world "i" | none
  guard (n = Number.ofNat i)
  guard (n.lt (.ofNat 3) = more)

theorem counted {env h i more} (ok : count env h i more = some ()) :
    Reads env.family (resume h).world env.scope "i" (num i) ∧
    (Number.ofNat i).lt (.ofNat 3) = more := by
  obtain ⟨v,read,rest⟩ := Assign.bind_some_iff.mp ok
  cases v <;> try cases rest; done
  rename_i d
  cases d <;> try cases rest; done
  obtain ⟨_,eq,b⟩ := Assign.bind_some_iff.mp rest
  have same := gate.mp eq
  subst_vars
  exact ⟨(ResourceEffect.looked_up read).2,gate.mp b⟩

def update (env : Env) (t : Heap) : Option Heap := do
  let u ← ResourceEffect.increment env (resume t).world env.scope "i"
  pure (store {(resume t) with world := u})

def loop (env : Env) : List Nat → Heap → Option Heap
  | [],h => do
    count env h 3 false
    pure h
  | i :: ns,h => do
    count env h i true
    let t ← step env (num i) h
    let u ← update env t
    loop env ns u

inductive Counted (env : Env) : List Nat → Heap → Heap → Prop where
  | stop : count env h 3 false = some () → Counted env [] h h
  | next : count env h i true = some () → step env (num i) h = some t →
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
    exact .next more body add (ih last)

def input (h : Heap) : Option (ObjectId × Heap) := do
  let (.object i,u) ← ResourceEffect.makeArray (resume h).world [num 0,num 1] | none
  pure (i,store {(resume h) with world := u})

def emit (env : Env) (k : Text) := step env (.primitive (.text k))

def enumerate (env : Env) (h : Heap) : Option Heap := do
  let (i,u) ← input h
  let (xs,t) ← ForIn.run (emit env) 32 u (ForIn.start i)
  guard (xs = [[48],[49]])
  pure t

def layout : Iteration.Indexed.Layout := ⟨0,31⟩

def iterate (env : Env) (h : Heap) : Option Heap := do
  let (i,u) ← input h
  let t ← Iteration.ArrayBody.drain layout (step env) [num 0,num 1] (Iteration.Indexed.start u i .value)
  pure t.heap

def traverse (env : Env) (h : Heap) : Header → Option Heap
  | .keys => enumerate env h
  | .values => iterate env h
  | .counter => do
    let f ← ResourceEffect.assign ⟨env,(resume h).world⟩ "i" (num 0)
    loop env [0,1,2] (store {(resume h) with world := f.heap})

inductive Traversed (env : Env) (h : Heap) : Header → Heap → Prop where
  | keys : input h = some (i,u) →
      ForIn.Walk (emit env) u (ForIn.start i) [[48],[49]] t → Traversed env h .keys t
  | values {z : Iteration.Indexed.World Carry} : input h = some (i,u) →
      Iteration.ArrayBody.Walk layout (step env) [num 0,num 1] (Iteration.Indexed.start u i .value) z →
      z.cursor.source = none → Traversed env h .values z.heap
  | counter : ResourceEffect.assign ⟨env,(resume h).world⟩ "i" (num 0) = some f →
      Counted env [0,1,2] (store {(resume h) with world := f.heap}) t →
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

end JsProof.Test262.ErmLoop

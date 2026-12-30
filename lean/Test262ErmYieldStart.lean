import Test262ErmYieldMethods

/-!
Await the yielded resource itself, create the first result and preserve the registration at suspension.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmYield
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
open AsyncGeneratorBrand (Phase validate empty_brand)
open IteratorResult (create Created created)

def openCaller : Option (Frame × State) := do
  let f ← ErmLocal.runLocal .async ["x","disposed"] [.variableDef "disposed" .array]
    ErmOrder.root.2.world
  let (i,t) := promise {world := f.heap}
  guard (i = 1)
  pure (f,t)

def readX (env : Env) (x : Ticket) (s : State) (req : Nat) : Option State := do
  guard (ResourceEffect.ref env s.world "x" = some x.receiver)
  let (i,t) := promise s
  guard (load .async t.world x.receiver "then" = some .undef)
  let a ← settle t i (delivered x.receiver)
  let b ← subscribe a i (.relay req)
  let c ← subscribe b req (.collect 1 0)
  let d ← subscribe c 1 (.complete 0)
  subscribe d 0 .observe

def Waiting (env : Env) (x : Ticket) (s : State) (req : Nat) (t : State) : Prop :=
  ResourceEffect.ref env s.world "x" = some x.receiver ∧
  ∃ i u a b c d, promise s = (i,u) ∧ Reads .async u.world x.receiver "then" .undef ∧
    settle u i (delivered x.receiver) = some a ∧ subscribe a i (.relay req) = some b ∧
    subscribe b req (.collect 1 0) = some c ∧ subscribe c 1 (.complete 0) = some d ∧
    subscribe d 0 .observe = some t

theorem waiting {env x s req t} (ok : readX env x s req = some t) :
    Waiting env x s req t := by
  obtain ⟨_,same,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,thenProp,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨a,settled,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨b,registered,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨c,inner,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨d,outer,last⟩ := Assign.bind_some_iff.mp rest
  exact ⟨gate.mp same,_,_,a,b,c,d,rfl,load_iff.mp (gate.mp thenProp),
    settled,registered,inner,outer,last⟩

def compare (ns : List Nat) (env : Env) (s : State) : Option State := do
  let f ← ResourceEffect.compare ⟨env,s.world⟩ false "disposed" (ErmFlow.values ns)
  pure {s with world := f.heap}

structure Pause where
  env : Env
  ticket : Ticket
  gen : Generator
  state : State

def start (p : Program) : Option Pause := do
  let (f,s) ← openCaller
  let (g,i,t) ← next initial s
  let (x,u) ← acquire {f with heap := t.world} "x" .async (ErmFlow.literal .async p.resource)
  let a ← readX u.env x {t with world := u.heap} i
  let b ← receive a (.relay i) x.receiver
  let (g',j,c) ← answer g (.object x.receiver) false b
  let d ← receive c (.collect 1 0) j
  let z ← compare p.before u.env d
  guard (ErmFlow.dense u.env [] z = some ())
  pure ⟨u.env,x,g',z⟩

def Paused (p : Program) (a : Pause) : Prop :=
  ∃ f s g i t u q b j c d, openCaller = some (f,s) ∧
    next initial s = some (g,i,t) ∧
    Registered {f with heap := t.world} "x" .async (ErmFlow.literal .async p.resource) a.ticket u ∧
    a.env = u.env ∧ Waiting a.env a.ticket {t with world := u.heap} i q ∧
    fire q (.relay i) = some (delivered a.ticket.receiver,b) ∧
    Answered g (.object a.ticket.receiver) false b a.gen j c ∧
    a.gen = ⟨.yielded,[]⟩ ∧ fire c (.collect 1 0) = some (delivered j,d) ∧
    compare p.before a.env d = some a.state ∧ ErmFlow.dense a.env [] a.state = some ()

theorem retained {p a} (ok : start p = some a) : Paused p a := by
  rw [start] at ok
  obtain ⟨⟨f,s⟩,call,rest⟩ := (Assign.bind_some_iff (x := openCaller)).mp ok
  obtain ⟨⟨g,i,t⟩,req,rest⟩ := (Assign.bind_some_iff (x := next initial s)).mp rest
  obtain ⟨⟨x,u⟩,entered,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨q,wait,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨b,wake,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨gen,j,c⟩,yielded,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨d,pulled,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨z,compared,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,empty,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  have first := answered yielded
  obtain ⟨_,_,_,_,_,_,phase⟩ := first
  exact ⟨f,s,g,i,t,u,q,b,j,c,d,call,req,registered entered,rfl,waiting wait,received wake,
    answered yielded,phase,received pulled,compared,gate.mp empty⟩

end JsProof.Test262.ErmYield

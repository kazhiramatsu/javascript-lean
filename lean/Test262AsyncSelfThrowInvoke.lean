import Test262AsyncSelfThrowPromise

/-!
Arguments are evaluated first. The helper validates the constructor and callback in the promise executor, distinguishes a synchronous throw from a failing then call, and reads the then method once for validation and again for invocation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncSelfThrow
open Objects
open Values (Number Text Datum)
open GeneratorMeta (ascii key num str flag V)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open HarnessSelf (equal same_iff returns exact_test)
open ResourceStack (gate)
open Async (Outcome Job)
open AsyncSelfDone (void Machine Reaction encode decode reserve settle subscribe drain Fifo)
open HarnessSelf (Path resolve make readName)

structure Actual where
  value : V
  body : Option Body

structure Input where
  expected : Option V
  func : Actual
  lead : Text

def actual (strict : Bool) (s : State) : Arg → Option (Actual × State)
  | .nonFunction .closure => none
  | .nonFunction x => do
    let (v,t) ← AsyncSelf.value strict s.world x
    pure (⟨v,none⟩,{s with world := t})
  | .thenable =>
    let (v,t) := callableThen s.world
    some (⟨v,none⟩,{s with world := t})
  | .promise msg => do
    let f ← fetch strict "Promise" s.world
    guard (property s.world f "resolve" = some (.object 40))
    let (e,h) ← AsyncSelf.makeError strict "Error" (some msg) s.world
    let (p,_,t) ← construct {s with world := h} (← result e false)
    pure (⟨p,none⟩,t)
  | .closure body =>
    let proto := match body with | .asyncFn _ => 28 | _ => 27
    let (i,t) := s.world.allocate {prototype := some proto}
    some (⟨.object i,some body⟩,{s with world := t})

def prepare (strict : Bool) (s : State) : Request → Option (Input × State)
  | .absent => some (⟨none,⟨.undef,none⟩,[]⟩,s)
  | .single =>
    let (i,h) := s.world.allocate HarnessSelf.functionObject
    some (⟨some (.object i),⟨.undef,none⟩,[]⟩,{s with world := h})
  | .pair name arg msg => do
    let expected ← resolve strict s.world name
    guard (HarnessSelf.callable expected)
    let (f,t) ← actual strict s arg
    let lead := match msg with | none => [] | some txt => txt ++ [32]
    pure (⟨some expected,f,lead⟩,t)

inductive Invocation where
  | fail (why : Reason)
  | promise (value : V) (id : Nat)
  | thenThrow (v : V) (name : Path)
  | pending (v : V)

def native (s : State) (r : Outcome) : Option (Invocation × State) := do
  let (v,i,t) ← construct s r
  pure (.promise v i,t)

def invoke (strict : Bool) (s : State) : Body → Option (Invocation × State)
  | .synchronous name => do
    let (.thrown _,t) ← HarnessSelf.Body.invoke strict (.construct name) s.world | none
    pure (.fail .sync,{s with world := t})
  | .thenThrow name =>
    let (v,h) := callableThen s.world
    some (.thenThrow v name,{s with world := h})
  | .ordinary x => do
    let (v,h) ← AsyncSelf.value strict s.world x
    if let .object _ := v then
      guard (property h v "then" = some .undef)
    pure (.fail .nonThenable,{s with world := h})
  | .field x => do
    let (field,h) ← AsyncSelf.value strict s.world x
    let (v,h) := thenObject field h
    guard (property h v "then" = some field)
    guard (HarnessSelf.callable field = false)
    pure (.fail .nonThenable,{s with world := h})
  | .native name => do
    let f ← fetch strict "Promise" s.world
    guard (property s.world f "reject" = some (.object 41))
    let e ← resolve strict s.world name
    let (v,h) ← make s.world e []
    native {s with world := h} (← result v true)
  | .asyncFn body => do
    let (c,h) ← body.invoke strict s.world
    let r ← match c with
      | .normal (some v) => result v false
      | .thrown e => result e true
      | _ => none
    native {s with world := h} r
  | .pending => do
    let v ← fetch strict "neverSettlingThenable" s.world
    pure (.pending v,s)

def process (strict : Bool) (dst : Nat) (target : Target) (s : State) :
    Invocation → Option State
  | .fail why => failure strict dst target.lead target.name why s
  | .promise v i => do
    guard (property s.world v "then" = some (.object 42))
    let (j,t) := reserve s
    guard (property t.world v "then" = some (.object 42))
    adopt dst j target (← link i j t)
  | .thenThrow v name => do
    hasMethod s.world v
    let (_,t) := reserve s
    hasMethod t.world v
    let (.thrown _,h) ← HarnessSelf.Body.invoke strict (.construct name) t.world | none
    failure strict dst target.lead target.name .badThen {t with world := h}
  | .pending v => do
    hasMethod s.world v
    let (j,t) := reserve s
    hasMethod t.world v
    adopt dst j target t

def executor (strict : Bool) (dst : Nat) (input : Input) (s : State) : Option State := do
  let some ctor := input.expected | failure strict dst input.lead [] .invalidCtor s
  let some body := input.func.body | failure strict dst input.lead [] .invalidCallback s
  let expected ← readName s.world ctor
  let (res,t) ← invoke strict s body
  process strict dst ⟨ctor,expected,input.lead⟩ t res

structure Opened where
  promise : V
  slot : Nat
  argument : V
  state : State

def launch (strict : Bool) (request : Request) (s : State) : Option Opened := do
  let (input,u) ← prepare strict s request
  let (promise,h) := asPromise u.world
  let (i,t) := reserve {u with world := h}
  let q ← executor strict i input t
  AsyncSelf.assertInstance strict q.world "Promise" promise
  pure ⟨promise,i,input.func.value,q⟩

end JsProof.Test262.AsyncSelfThrow

import FlowForward
import ObjectBoundConstruct

/-!
Base construction uses the current heap, including all effects of the
argument list. A bound wrapper prepends its arguments and can redirect
new.target. It never supplies its bound receiver to the constructor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Construction
open Objects.BoundForward (redirected baseResult)

inductive Kind where
  | base
  -- No upfront allocation. A derived body, proxy or Error constructor allocates its own result.
  | derived
  | wrapper (slots : BoundFunction)
  | other
  | missing

def classify (m : Module) (h : Heap) (i : Nat) : Kind :=
  match Module.functionAt m i with
  | some _ => .base
  | none =>
    match Module.nativeAt m i with
    | some (_,method) =>
      match method with
      | .error _ => .derived
      | _ => .other
    | none =>
      match closureAt h i with
      | some f => match f.mode with
        | .ordinary => .base
        | .proxyCall _ canConstruct => if canConstruct then .derived else .other
        | .classCtor data => if data.derived then .derived else .base
        | _ => .other
      | none =>
        match boundAt h i with
        | some b => .wrapper b
        | none => if (h.node i).isSome then .other else .missing

structure Route where
  body : Nat
  newTarget : Nat
  prefixArgs : List Val
  derived : Bool
  deriving Repr

/-- All immutable bound slots are inspected before any prototype read.
A freshly bound function points to a smaller address. Its address plus
one suffices for the whole chain. Exhaustion on malformed heaps cannot
manufacture a JavaScript exception. -/
def route (m : Module) (h : Heap) : Nat → Nat → Nat → List Val → Option (Exit Route)
  | 0, _, _, _ => none
  | n+1, i, nt, prior =>
    match classify m h i with
    | .base => some (.ok ⟨i,nt,prior,false⟩)
    | .derived => some (.ok ⟨i,nt,prior,true⟩)
    | .other => some (.error .typeError)
    | .missing => none
    | .wrapper b => route m h n b.target (redirected i b.target nt) (b.args ++ prior)

def resolve (m : Module) (h : Heap) (i nt : Nat) :=
  route m h (i + 1) i nt []

def checked (m : Module) (i nt : Nat) : Action Route :=
  .read fun s => Act.lift "invalid construction path" (resolve m s.heap i nt)

def freshWorld (s : World) (proto : Nat) : World :=
  {s with heap := (s.heap.allocate {prototype := some proto}).2}

def allocate (m : Module) (proto : Val) : Action Nat :=
  let i := match proto with | .object i => i | _ => 0
  .read fun s =>
    if Proxy.compactFunction m s.heap i then .blocked "prototype is a function"
    else if (s.heap.node i).isSome then
      .write (freshWorld s i) (Act.pure s.heap.nodes.length)
    else .blocked "missing construction prototype"

def call (r : Route) (args : List Val) (fresh : Nat) : Action Val :=
  Act.bind (.send (.enterNew r.body fresh r.newTarget (r.prefixArgs ++ args))) fun out =>
    Act.pure (.object (baseResult fresh out))

def buildBase (m : Module) (r : Route) (args : List Val) : Action Val :=
  Act.bind (Act.readAt m r.newTarget (key "prototype")) fun proto =>
    Act.bind (allocate m proto) (call r args)

/-- A derived constructor has no receiver at entry. Only a super call
can allocate it, and an explicit object return can bypass that call. -/
def build (m : Module) (r : Route) (args : List Val) : Action Val :=
  if r.derived then .send (.derived r.body r.newTarget (r.prefixArgs ++ args))
  else buildBase m r args

def direct (m : Module) (target : Val) (args : List Val) : Action Val :=
  match target with
  | .object i => Act.bind (checked m i i) fun r => build m r args
  | _ => Act.stop .typeError

def collect (m : Module) (r : Route) : Val → Action Val
  | .object i => Act.bind (Forward.provide (Forward.reads m) none i) (build m r)
  | _ => Act.stop .typeError

/-- An omitted newTarget defaults to target. A present undefined is
an error. Both constructibility checks precede Get(args, "length"). -/
def reflect (m : Module) : List Val → Action Val
  | .object i :: array :: [] =>
    Act.bind (checked m i i) fun r => collect m r array
  | .object i :: array :: .object nt :: _ =>
    Act.bind (checked m i nt) fun r =>
      Act.bind (checked m nt nt) fun _ => collect m r array
  | _ => Act.stop .typeError

end JsProof.Flow.Construction

import Test262UsingThenRealm
import Test262PromiseMethodExec
import Test262PromiseMethodOnce

/-!
DisposeResources, Await and NewPromiseResolveThenableJob (draft §§7.5.4, 27.10.5.3, 27.5.2.2). A thenable is read synchronously. Its selected method, receiver and newly issued resolving pair belong to a later FIFO job. The Await reaction restores the disposal cursor directly. It allocates no Promise.then result. The actual asyncTest subscription does allocate one.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingThen
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open PromiseMethod (Pair Method Job World)

def Response.method : Response → Method
  | .resolve _ => .custom [.invoke false (.literal .undef)]
  | .raise => .custom [.raise (.literal (.flag true))]
  | .idle => .custom []

def receiver := Async.Value.object 26
def worker : Pair := ⟨0,0⟩
def awaited : Pair := ⟨1,1⟩
def bridge : Pair := ⟨2,2⟩
def resolver : Pair := ⟨1,3⟩

-- No arguments to resolve() binds its first formal parameter to undefined.
def resolverArgument : List V → V := fun xs => xs.head?.getD .undef

theorem missing_argument (explicitArgument : Bool) :
    resolverArgument (if explicitArgument then [.undef] else []) = .undef := by
  cases explicitArgument <;> rfl

def method (p : Program) (i : ObjectId) : Option Method :=
  if i = 25 then some p.response.method else none

def root : World := {nextObject:=returned.nodes.length}

def load (p : Program) : Option World := do
  let .object fn ← ResourceStack.load .async returned 26 "then" | none
  guard (ResourceStack.callable returned fn)
  return PromiseMethod.install root.allocate receiver (.callable (← method p fn))

def awaitTag : PromiseMethod.Tag := .reaction worker (.thenPair .absent .absent)
def finish : PromiseMethod.Link :=
  .thenPair (.callback [.report (.literal .undef)]) .done

def start (p : Program) : Option World := do
  let t ← load p
  let (id,t) ← PromiseMethod.immediate t false receiver
  let u ← t.listen id worker.dest awaitTag
  PromiseMethod.connect u worker.dest finish

def result : Async.Outcome → Option (Resources.Pending V)
  | .fulfilled (.scalar d) => some (.ok (.primitive d))
  | .rejected (.scalar d) => some (.error (.primitive d))
  | _ => none

def resume (t : World) (r : Async.Outcome) : Option World := do
  let (rest,_) := Resources.continueWith 39 tail (← result r) true returned
  let .done saved := Resources.next rest | none
  match saved with
  | .ok _ => t.attempt worker Async.unitResult
  | .error (.primitive d) => t.attempt worker (.rejected (.scalar d))
  | _ => none

def handle (s : World) : Job → Option World
  | (.reaction cap (.thenPair .absent .absent),r) =>
    if cap = worker then resume s r else none
  | j => PromiseMethod.handle s j

def engine : Reactions.Engine World Job := ⟨fun s => s.tasks.queue,PromiseMethod.pop,handle⟩

def run (p : Program) : Option World := do
  engine.run (← start p) 3

def verify (p : Program) : Bool :=
  match p.response with
  | .resolve _ => true
  | _ => false

def trace (p : Program) : List Job := [
  PromiseMethod.deferredJob awaited.dest receiver p.response.method,
  (awaitTag,Async.unitResult),
  (.reaction bridge finish,Async.unitResult)
]

theorem continued (v : V) :
    let (rest,h) := Resources.continueWith 39 tail (.ok v) true returned
    h = returned ∧ rest.hasAwaited = true ∧ Resources.next rest = .done (.ok .undef) :=
  ⟨rfl,rfl,rfl⟩
end JsProof.Test262.UsingThen

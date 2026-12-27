import Test262AsyncPromiseFinallySyntax

/-!
Invocation arity, callback length and wrapper forwarding arity have independent meanings. Both resolving functions contain the same pair and differ only in the selected operation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseFinally
open Async (Outcome)
open PromiseMethod (Pair)

def Generated.arity : Generated → Nat
  | .captured _ => 0
  | .thenFinally _ | .resolving .. => 1

def Generated.name (_ : Generated) : Values.Text := []

-- Generated functions all have [[Call]]. None of the relevant
-- CreateBuiltinFunction calls supplies a [[Construct]] internal method.
inductive FunctionKind where
  | ordinary
  | generated (fn : Generated)
  deriving Repr

def FunctionKind.constructible : FunctionKind → Bool
  | .ordinary => true
  | .generated _ => false

inductive Construction where
  | typeError | allowed
  deriving Repr, DecidableEq

def construct (target newTarget : FunctionKind) : Construction :=
  if target.constructible && newTarget.constructible then .allowed else .typeError

def helper (x : Generated) : Bool :=
  construct .ordinary (.generated x) == .allowed

theorem cannot_construct (x : Generated) :
    helper x = false ∧ construct (.generated x) (.generated x) = .typeError :=
  ⟨rfl,rfl⟩

def Generated.invoke : Generated → Option Outcome
  | .captured r => some r
  | _ => none

def Route.arguments : Route → List Handler
  | .cleanup => [.generated (.thenFinally false),.generated (.thenFinally true)]
  | .returned => [.returned]
  | .observer both => if both then [.observer,.observer] else [.observer]
  | .host => [.done,.done]
  | .recover r => [.generated (.captured r)]
  | .forward cap => [.generated (.resolving cap false),.generated (.resolving cap true)]

def argument : List Handler → Nat → Option Handler
  | [],_ => none
  | h::_,0 => some h
  | _::rest,i+1 => argument rest i

def Call.get (c : Call) (reject : Bool) : Option Generated := do
  let .generated fn ← argument c.route.arguments (if reject then 1 else 0) | none
  return fn

def File.exposes (f : File) (r : Route) : Bool :=
  match f with
  | .count .. => false
  | .reuse .. => true
  | .thunk .. | .resolving .. => r.internal

def File.forwarded (f : File) (r : Route) : Nat :=
  if !f.exposes r then r.arguments.length else
  match f with
  | .thunk false .. => 1
  | _ => 2

def makeCall (f : File) (s : State) (source : Nat) (route : Route) : Call :=
  ⟨source,route,s.world.fresh,f.exposes route,f.forwarded route⟩

theorem thunk_argument (f : File) (s : State) (id : Nat) (r : Outcome) :
    let c := makeCall f s id (.recover r)
    c.source = id ∧ c.route.arguments.length = 1 ∧
    c.get false = some (.captured r) ∧ c.get true = none ∧
    (Generated.captured r).arity = 0 ∧ (Generated.captured r).name = [] ∧
    (Generated.captured r).invoke = some r := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem pair_arguments (f : File) (s : State) (id : Nat) (cap : Pair) :
    let c := makeCall f s id (.forward cap)
    c.source = id ∧ c.route.arguments.length = 2 ∧
    ∀ reject, c.get reject = some (.resolving cap reject) ∧
      (Generated.resolving cap reject).arity = 1 ∧ (Generated.resolving cap reject).name = [] := by
  refine ⟨rfl,rfl,?_⟩
  intro reject
  cases reject <;> exact ⟨rfl,rfl,rfl⟩

theorem one_passed (s : State) (id : Nat) (table : List Expected) (n m : Nat) (cap : Pair) :
    let c := makeCall (.thunk false table n m) s id (.forward cap)
    c.route.arguments.length = 2 ∧ c.forwarded = 1 := ⟨rfl,rfl⟩

theorem undefined_second (s : State) (id : Nat) (b : Bool) (a x y z : Nat) (r : Outcome) :
    let c := makeCall (.reuse b a x y z) s id (.recover r)
    c.route.arguments.length = 1 ∧ c.get true = none ∧ c.forwarded = 2 := ⟨rfl,rfl,rfl⟩

end JsProof.Test262.AsyncPromiseFinally

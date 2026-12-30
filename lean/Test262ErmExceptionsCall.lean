import Test262ErmAdopt
import Test262ErmFailure

/-!
Synchronous failures use the shared resource drain. Failed callbacks carry the actual post-construction state and the original thrown identity.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmExceptions
open JsProof.Test262.Runtime (Tokens Lexeme)
open JsProof.Objects
open JsProof.Values (Text)
open ResourceStack (Family load gate Reads load_iff)
open GeneratorMeta (V key num flag ascii str)
open ResourcePromise (World)
open ResourceEffect (Frame Env resolve hooks)
open ErmOrder (Method)
open ErmLocal (runLocal local_trace stack useName)

open ErmFailure (Captured Which create)
open ErmFlow (acquire registered)
open UsingRun (Ticket)
open Resources (Entry Invocation)

abbrev lex := ErmSync.lex

structure User where
  message : Text
  value : Nat
  returned : Nat
  deriving Repr, Lean.ToExpr

structure Fresh where
  value : Nat
  message : Text
  deriving Repr, Lean.ToExpr

inductive Target where
  | prior | both | stack
  deriving Repr, Lean.ToExpr, DecidableEq

structure Pair where
  first : Text
  second : Text
  a : Nat
  b : Nat
  error : Which
  suppressed : Which
  deriving Repr, Lean.ToExpr

structure Program where
  names : List String
  before : User
  after : User
  raised : Fresh
  scalar : Nat
  prior : Pair
  both : Pair
  deriving Repr, Lean.ToExpr

def failing (n : Nat) (x : Option String) : ResourceEffect.Literal :=
  ⟨some ("value",num n),[.method .sync ⟨false,.fail x⟩]⟩

def fail (m : Text) (env : Env) : Resources.Invoke ResourcePromise.Data := fun a h => do
  let (i,t) ← ErmFailure.invoke (.single 0 m) env h a
  pure (.error (.object i),t)

theorem thrown {m env a h r t} (ok : fail m env a h = some (r,t)) :
    ∃ i v x, a.thisArg = .object v ∧ a.args = [] ∧
      ResourceEffect.callback env h a.fn = some ⟨false,.fail x⟩ ∧
      ErmFailure.reason (.single 0 m) env h x = some (i,t) ∧ r = .error (.object i) := by
  obtain ⟨⟨j,u⟩,invoke,last⟩ := Assign.bind_some_iff.mp ok
  cases last
  obtain ⟨v,x,receiver,args,code,error,_⟩ := ErmFailure.invoked invoke
  exact ⟨j,v,x,receiver,args,code,error,rfl⟩

structure Scope where
  env : Env
  entries : List Entry
  prior : Resources.Pending V
  world : World

def release (scope : Scope) (invoke : Resources.Invoke ResourcePromise.Data) :
    Option (ObjectId × World) := do
  let (.error (.object e),h) ← Resources.drain 39 invoke scope.entries scope.prior scope.world | none
  pure (e,h)

theorem released {scope invoke e t} (ok : release scope invoke = some (e,t)) :
    Resources.Drained 39 invoke scope.entries scope.prior scope.world (.error (.object e),t) := by
  obtain ⟨⟨r,u⟩,drain,last⟩ := Assign.bind_some_iff.mp ok
  cases r <;> try cases last; done
  rename_i v
  cases v <;> cases last
  exact Resources.drain_iff.mp drain

def check (h : World) (id : ObjectId) (name : String) (ctor : ObjectId) : Option Unit := do
  guard (load .sync h 2 name = some (.object ctor))
  guard (load .sync h id "constructor" = some (.object ctor))

theorem checked {h id name ctor} (ok : check h id name ctor = some ()) :
    Reads .sync h 2 name (.object ctor) ∧ Reads .sync h id "constructor" (.object ctor) := by
  obtain ⟨_,global,last⟩ := Assign.bind_some_iff.mp ok
  exact ⟨load_iff.mp (gate.mp global),load_iff.mp (gate.mp last)⟩

end JsProof.Test262.ErmExceptions

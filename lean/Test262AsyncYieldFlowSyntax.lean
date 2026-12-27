import Test262AsyncEdgeComplete
import Test262GeneratorMetaRealm
import Test262AsyncFromSyncSyntax

/-!
Queued next requests for async function* expressions. A client attaches a result check to the request Promise and a success/error reaction to the Promise returned by that check. The optional constructor helper observes the callable and constructibility capabilities of a resolving function.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncYieldFlow
open Values (Datum Text)
open GeneratorMeta (fn functionProto key num str Role)

abbrev Value := Async.Value
def undef : Async.Value := .scalar .undef

/-- Resolving functions have a shared single-use cell. Neither the
function nor the scalar argument is a thenable in these scripts. -/
inductive Resolver where
  | resolve | reject
  deriving Lean.ToExpr, DecidableEq

def Resolver.value : Resolver → Async.Value
  | .resolve => .object 0
  | .reject => .object 1

def metadata (v : Async.Value) (length : Nat) (name : Text) : Bool :=
  let callback := fn functionProto "" 1
  let role := Role.builtIn
  (decide (v = Resolver.resolve.value) || decide (v = Resolver.reject.value)) &&
    role.callable && !role.constructible &&
    decide (callback.own (key "length") = some (.data (num length) false false true)) &&
    decide (callback.own (key "name") = some (.data (.primitive (.text name)) false false true))

theorem resolver_metadata (r : Resolver) :
    metadata r.value 1 [] = true ∧ Role.builtIn.constructible = false := by
  cases r <;> exact ⟨rfl,rfl⟩

structure Reply where
  value : Async.Value
  done : Bool
  deriving Lean.ToExpr, DecidableEq

inductive Expect where
  | value (datum : Datum) (done : Bool)
  | function (length : Nat) (name : Text)
  deriving Lean.ToExpr

def Expect.agrees (e : Expect) (r : Reply) : Bool :=
  match e with
  | .value v d => Async.Value.same r.value (.scalar v) && decide (r.done = d)
  | .function length name => metadata r.value length name

theorem agrees_iff (v : Datum) (d : Bool) (r : Reply) :
    (Expect.value v d).agrees r = true ↔ r.value = .scalar v ∧ r.done = d := by
  rw [Expect.agrees,Bool.and_eq_true,Async.Value.same_iff,decide_eq_true_iff]

structure Client where
  expect : Expect
  last : Bool
  deriving Lean.ToExpr

inductive Input where
  | literal | promise | thenable
  deriving Lean.ToExpr, DecidableEq

inductive Body where
  | awaiting (how : Input) (value : Datum)
  | nested (value : Datum)
  | pair (value : Datum)
  | line (discarded : Nat)
  | delegate
  | expose (callback : Resolver)
  deriving Lean.ToExpr

structure Program where
  body : Body
  clients : List Client
  deriving Lean.ToExpr

def helper : Body → Bool
  | .expose _ => true
  | _ => false

def yields (v : Async.Value) : Reply := ⟨v,false⟩
def endReply : Reply := ⟨undef,true⟩

/-- Independent source-level predictions. Every next request receives
its own fresh iterator result. The last exposed resolving function is
itself yielded, so the generator remains suspended. -/
def replies : Body → List Reply
  | .awaiting _ v => [yields (.scalar v),endReply]
  | .nested v => [yields (.scalar v),yields undef,endReply]
  | .pair v => [yields undef,endReply,yields (.scalar v),endReply]
  | .line _ => [yields undef,endReply]
  | .delegate => [endReply]
  | .expose r => [yields r.value]

def waits : Body → Nat
  | .awaiting .thenable _ => 3
  | .awaiting _ _ | .nested _ | .pair _ | .expose _ => 2
  | .line _ | .delegate => 1

def budget (p : Program) : Nat := waits p.body + 2*p.clients.length

end JsProof.Test262.AsyncYieldFlow

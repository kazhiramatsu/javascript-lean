import Test262AsyncPromiseOrderEffects
import Test262AsyncPromiseIterIterator

/-!
Native combinators with synchronous iterator failures, plain values, object identity, retained resolvers and dense result inspection. Array construction is eager. A client either observes an actual settlement or demonstrates the pending chain of an empty race alongside a separate completed chain.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseInputs
open PromiseMethod (Pair World Statement)
open AsyncPromiseIter (Op)
open AsyncPromiseOrder (Group Rows State)
open Async (Outcome)

inductive Bad where
  | number (n : Nat)
  | errorObject
  | getterThrows
  | getterObject (key : Values.Text)
  | nextThrows
  deriving Repr, Lean.ToExpr

inductive Source where
  | dense (items : List PromiseMethod.Expr)
  | namedArray
  | broken (arg : Bad)
  deriving Repr, Lean.ToExpr

inductive Probe where
  | truth
  | array
  | arrayPrototype
  | fresh
  | length (n : Nat)
  | cell (index : Nat) (x : PromiseMethod.Expr)
  | promise (name : String)
  | instanceOf (typeError : Bool)
  | same (x : PromiseMethod.Expr)
  | settled (items : List (Bool × PromiseMethod.Expr))
  deriving Repr, Lean.ToExpr

structure Assertion where
  probe : Probe
  complaint : Option Values.Text := none
  deriving Repr, Lean.ToExpr

inductive Alternative where
  | absent
  | complain (msg : Values.Text)
  | throws
  deriving Repr, Lean.ToExpr

inductive Client where
  | inspect (rejection : Bool) (tests : List Assertion) (other : Alternative) (direct : Bool)
  | pending
  deriving Repr, Lean.ToExpr

structure File where
  setup : List Statement
  op : AsyncPromiseIter.Op
  source : Source
  save : Option String
  client : Client
  later : List Statement
  helper : Bool
  deriving Repr, Lean.ToExpr

inductive Fault where
  | typeError | ordinaryError | saved
  deriving Repr, DecidableEq

structure Failure where
  kind : Fault
  value : Async.Value
  trace : AsyncPromiseIter.Trace
  deriving Repr

inductive Origin where
  | array (identity : Async.Value) (g : Group)
  | abrupt (cap : Pair) (failure : Failure)
  deriving Repr

def Origin.cap : Origin → Pair
  | .array _ g => g.cap
  | .abrupt cap _ => cap

structure Context where
  origin : Origin
  watcher : Pair
  child : Pair
  deriving Repr

structure Snapshot where
  context : Context
  state : State
  deriving Repr

def marker : AsyncPromiseOrder.Link := ⟨.absent,.absent⟩
def hostLink : AsyncPromiseOrder.Link := ⟨.done,.done⟩

def tag (cap : Pair) := PromiseMethod.Tag.reaction cap (.thenPair .absent .absent)

end JsProof.Test262.AsyncPromiseInputs

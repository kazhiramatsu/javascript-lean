import Test262PromiseMethod
import Test262AsyncPromiseIterSyntax

/-!
An assignment receives the return value of a resolver function. Each promise's own settlement and the observer of that settlement have separate identities. Helpers are a capability of the source profile.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseResolve
open PromiseMethod

-- First register an optional forwarding link. Then observe fulfillment or
-- rejection of its result. The helper has one extra reaction for $DONE.
structure Watch where
  before : List Link
  fulfilled : Handler
  rejected : Handler
  expectRejection : Bool
  lateWarning : Option Values.Text := none
  helper : Bool := false
  deriving Repr, Lean.ToExpr

structure Request where
  reject : Bool
  argument : PromiseMethod.Expr
  deriving Repr, Lean.ToExpr

inductive Timing where
  | immediate (call : Request) (replace : Bool)
  | deferred (save : List Call) (custom : Option (List Call))
      (prior : Option (String × PromiseMethod.Expr)) (saved : String) (input : PromiseMethod.Expr)
  deriving Repr, Lean.ToExpr

inductive Entry where
  | named (executor : List Call)
  | assigned (name : String) (timing : Timing) (expected : Values.Datum) (watch : Watch)
  deriving Repr, Lean.ToExpr

structure File where
  setup : List Statement
  species : Bool
  entry : Entry
  deriving Repr, Lean.ToExpr

def File.helper (p : File) : Bool :=
  match p.entry with
  | .named _ => false
  | .assigned _ _ _ watch => watch.helper

-- Snapshots bracket the actual resolver call. The argument has already
-- been evaluated in entered. Exited precedes assigning the result to
-- the local Script variable named returnValue.
structure Receipt where
  cap : Pair
  requested : Async.Outcome
  entered : World
  exited : World
  returned : Async.Value
  deriving Repr

def Receipt.written (r : Receipt) : World :=
  r.exited.bind "returnValue" (.value r.returned)

structure Inspection where
  watched : Nat
  handler : Pair
  reject : Bool
  lateWarning : Option Values.Text
  deriving Repr

-- The only supported changes to a genuine input promise. Changing its
-- constructor inserts a throwing species accessor. Replacing the own
-- then again installs a counter-only method after the first lookup.
structure Hooks where
  species : Option Nat := none
  late : Option Nat := none
  deriving Repr

structure Context where
  cap : Pair
  inspect : Inspection
  hooks : Hooks
  receipt : Option Receipt
  deriving Repr

structure Snapshot where
  info : Context
  world : World
  deriving Repr

-- Synchronous assertion failure terminates the Script before the
-- successful-drain contract can be considered. It is observable even
-- if the world already has queued jobs.
inductive Launch where
  | assertion (receipt : Receipt) (beforeExit : World)
  | ready (initial : Snapshot)
  deriving Repr

end JsProof.Test262.AsyncPromiseResolve

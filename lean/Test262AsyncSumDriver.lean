import Test262AsyncSumRealm
import Test262CompoundNumbers

/-!
Await first suspends on a freshly fulfilled number. The returned promise is still pending when then subscribes. A failed equality throws in the fulfillment handler and rejects only the dependent promise. No $DONE is issued in that branch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncSum
open JsProof.Values (Number Datum Text)
open AsyncEdge (Driver Op Execution)
open GeneratorMeta (V key flag str ascii)

structure Program where
  a : Number
  b : Number
  expect : Number
  deriving Repr, Lean.ToExpr

inductive Tag where
  | first
  | second (left : Number)
  | report
  deriving Repr

structure Data where
  assertions : Nat := 1
  callbacks : List (List Async.Value) := []

abbrev Stage := AsyncEdge.World Tag Data
abbrev Job := Async.Job Tag
abbrev Action := Option (Data × List (AsyncEdge.Op Tag))

def value (n : Number) : Async.Value := .scalar (.number n)
def normal (n : Number) : Async.Outcome := .fulfilled (value n)

def launch (p : Program) : Action := do
  guard (prototype = some true)
  pure ({},[.alloc,.alloc,.settle Slot.left.number (normal p.a),
    .on Slot.left.number .first,.alloc,.on Slot.result.number .report])

def sum := Compound.ArithmeticNumber.sum

def raise := Async.Outcome.rejected (.testError 0)

def finish (success : Bool) := if success then Async.unitResult else raise

def record (d : Data) (success : Bool) : Data :=
  {assertions := d.assertions+1,callbacks := if success then d.callbacks ++ [[]] else d.callbacks}

def resume (p : Program) (fresh : Nat) (d : Data) : Job → Action
  | (.first,.fulfilled (.scalar (.number n))) =>
    some (d,[.alloc,.settle fresh (normal p.b),.on fresh (.second n)])
  | (.second n,.fulfilled (.scalar (.number m))) => do
    let z ← sum n m
    pure (d,[.settle Slot.result.number (normal z)])
  | (.report,.fulfilled v) =>
    let pass := v.same (value p.expect)
    some (record d pass,[.settle Slot.chainedResult.number (finish pass)])
  | _ => none

def valid (d : Data) := decide (d.assertions = 2 ∧ d.callbacks = [[]])

def driver (p : Program) : Driver Tag Data := ⟨launch p,resume p,valid⟩

def history (p : Program) (z : Number) : List Job :=
  [(.first,normal p.a),(.second p.a,normal p.b),(.report,normal z)]

def issued (p : Program) : Stage :=
  let q := ({} : Async.State Tag).alloc.alloc.notify Slot.left.number [] (normal p.a)
  let t := q.alloc.put Slot.result.number (.pending [.report])
  ⟨{},{t with queue := [(.first,normal p.a)]}⟩

def held (p : Program) : Stage :=
  let t := (AsyncEdge.pop (issued p)).tasks.alloc.notify Slot.right.number [] (normal p.b)
  ⟨{},{t with queue := [(.second p.a,normal p.b)]}⟩

def done (p : Program) (z : Number) : Stage :=
  ⟨{},(AsyncEdge.pop (held p)).tasks.notify Slot.result.number [.report] (normal z)⟩

def ended (p : Program) (z : Number) (pass : Bool) : Stage :=
  ⟨record {} pass,(AsyncEdge.pop (done p z)).tasks.notify Slot.chainedResult.number [] (finish pass)⟩

theorem start (p : Program) : (driver p).launch = some (issued p) := rfl

theorem waiting (p : Program) :
    (issued p).tasks.lookup Slot.result.number = some (.pending [.report]) ∧
    (issued p).tasks.lookup Slot.chainedResult.number = some (.pending []) ∧
    (issued p).tasks.lookup Slot.left.number = some (.settled (normal p.a)) ∧
    (issued p).tasks.lookup Slot.right.number = none ∧
    (held p).tasks.lookup Slot.right.number = some (.settled (normal p.b)) ∧
    (held p).tasks.lookup Slot.result.number = some (.pending [.report]) ∧
    (held p).data.callbacks = [] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem status (p : Program) (z : Number) (pass : Bool) :
    let w := ended p z pass
    w.tasks.lookup Slot.result.number = some (.settled (normal z)) ∧
    w.tasks.lookup Slot.chainedResult.number = some (.settled (finish pass)) ∧
    w.tasks.lookup Slot.left.number = some (.settled (normal p.a)) ∧
    w.tasks.lookup Slot.right.number = some (.settled (normal p.b)) ∧
    w.tasks.queue = [] ∧ w.tasks.unhandled = (if pass then [] else [Slot.chainedResult.number]) ∧
    w.data.assertions = 2 ∧ w.data.callbacks = (if pass then [[]] else []) := by
  cases pass <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end JsProof.Test262.AsyncSum

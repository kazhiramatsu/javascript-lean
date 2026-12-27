import Test262AsyncGeneratorBrandCall

/-!
Per-site request ids are 2i, and children are 2i+1. Registration of all immediate rejection handlers precedes Promise.all. That call allocates its result promise, then one ignored promise for each PerformPromiseThen. The clients of the result are an empty fulfillment callback and the terminal report pair. Program.commands_eq justifies reducing every initial dispatch to its verified native receiver check.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorBrand
def invokeAll : Nat → List Call → Option Ops
  | _, [] => some []
  | i, c :: cs => do
    let ops ← c.invoke i
    return ops ++ (← invokeAll (i+1) cs)

def rejectAll : Nat → List Call → Ops
  | _, [] => []
  | i, c :: cs => rejection i c.expected ++ rejectAll (i+1) cs

def tests : Nat → List Call → List Job
  | _, [] => []
  | i, c :: cs => probe i c.expected :: tests (i+1) cs

theorem issued (i : Nat) (cs : List Call) :
    invokeAll i cs = some (rejectAll i cs) := by
  induction cs generalizing i with
  | nil => rfl
  | cons c cs ih =>
    rw [invokeAll,c.issues,ih]
    rfl

def collect : Nat → List Call → Ops
  | _, [] => []
  | i, _ :: cs => .alloc :: .on (child i) (.collect i) :: collect (i+1) cs

def elements : Nat → List Call → List Job
  | _, [] => []
  | i, _ :: cs => (.collect i,Async.unitResult) :: elements (i+1) cs

def group (n : Nat) := request n
def hidden (n i : Nat) := group n + 1 + i
def passed (n : Nat) := hidden n n
def terminal (n : Nat) := passed n + 1
def array (n : Nat) : Async.Outcome := .fulfilled (.object n)

def Program.attach (p : Program) : Ops :=
  let n := p.calls.length
  .alloc :: (collect 0 p.calls ++
    [.alloc,.on (group n) .pass,.alloc,.on (passed n) .done])

def Program.commands (p : Program) : Ops := rejectAll 0 p.calls ++ p.attach

theorem Program.commands_eq (p : Program) :
    (do
      let first ← invokeAll 0 p.calls
      return first ++ p.attach) = some p.commands := by
  rw [issued]; rfl

def subscriptions : Ops → List Site
  | [] => []
  | .on _ k :: ops => k :: subscriptions ops
  | .alloc :: ops | .settle _ _ :: ops => subscriptions ops

def tag (j : Job) := j.1

def Program.sites (p : Program) :=
  (tests 0 p.calls).map tag ++ ((elements 0 p.calls).map tag ++ [.pass,.done])

theorem collecting (i : Nat) (cs : List Call) (ops : Ops) :
    subscriptions (collect i cs ++ ops) = (elements i cs).map tag ++ subscriptions ops := by
  induction cs generalizing i with
  | nil => rfl
  | cons c cs ih =>
    change Site.collect i :: subscriptions (collect (i+1) cs ++ ops) = _
    rw [ih]
    rfl

theorem inspecting (i : Nat) (cs : List Call) (ops : Ops) :
    subscriptions (rejectAll i cs ++ ops) = (tests i cs).map tag ++ subscriptions ops := by
  induction cs generalizing i with
  | nil => rfl
  | cons c cs ih =>
    change Site.inspect i c.expected :: subscriptions (rejectAll (i+1) cs ++ ops) = _
    rw [ih]
    rfl

theorem Program.registered (p : Program) : subscriptions p.commands = p.sites := by
  rw [commands,inspecting,attach,subscriptions,collecting]
  rfl

end JsProof.Test262.AsyncGeneratorBrand

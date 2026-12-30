import Test262AsyncEdgeQueue

/-!
The outer promise is created before parameter evaluation. The parent call settles its own promise immediately. Await uses that native promise, whereas then allocates a third promise. A default parameter retains the awaited promise as x. The body form writes the resumed value instead.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncClassSuper
open JsProof.Values (Text)

inductive Phase where
  | body
  | parameter
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Task where
  | compare
  | report
  deriving Repr, DecidableEq

abbrev State := Async.State Task
abbrev Job := Async.Job Task

structure Data where
  localX : Async.Value
  assertions : List (Async.Value × Async.Value) := []
  reports : List (List Async.Value) := []
  deriving Repr, DecidableEq

abbrev World := AsyncEdge.World Task Data
abbrev Driver := AsyncEdge.Driver Task Data
abbrev Reply := Option (Data × List (AsyncEdge.Op Task))

def undef : Async.Value := .scalar .undef
def operand : Async.Value := .promise 1
def string (s : Text) := Async.Value.scalar (.text s)
def success := Async.Outcome.fulfilled undef
def failure := Async.Outcome.rejected (.testError 0)

def empty : State := {}
def fulfilled (v : Text) := Async.Outcome.fulfilled (string v)

def suspended (p : Phase) : Data :=
  {localX := match p with | .body => undef | .parameter => operand}

def fromArgument : List Async.Value → Option Async.Value
  | [] | [.scalar .undef] => some operand
  | _ => none

def awaited (p : Phase) (args : List Async.Value) : Option Async.Value := do
  match p with
  | .body =>
    guard (args = [])
    pure operand
  | .parameter => fromArgument args

def before (p : Phase) (v : Text) : Reply := do
  let .promise i ← awaited p [] | none
  pure (suspended p,[.alloc,.alloc,.settle 1 (fulfilled v),.on i .compare,.alloc,.on 0 .report])

def check (x expected : Async.Value) :=
  if x.same expected then success else failure

def useX (p : Phase) (d : Data) (x : Async.Value) : Data :=
  {d with localX := match p with | .body => x | .parameter => d.localX}

def resume (p : Phase) (d : Data) (x expected : Async.Value) : Data :=
  let d := useX p d x
  {d with assertions := d.assertions ++ [(x,expected)]}

def done (d : Data) (arg : Async.Value) : Data :=
  {d with reports := d.reports ++ [[arg]]}

def payload : Async.Outcome → Async.Value
  | .fulfilled x | .rejected x => x

def handle (p : Phase) (expected : Async.Value) (_ : Nat) (d : Data) : Job → Reply
  | (.compare,.fulfilled x) =>
    some (resume p d x expected,[.settle 0 (check x expected)])
  | (.compare,.rejected e) => some (d,[.settle 0 (.rejected e)])
  | (.report,out) => some (done d (payload out),[.settle 2 success])

def accept (d : Data) := decide (d.reports = [[undef]]) &&
  match d.assertions with
  | [(x,y)] => x.same y
  | _ => false

def driver (p : Phase) (v expected : Text) : Driver :=
  ⟨before p v,handle p (string expected),accept⟩

def parentFinished (x : Text) : State := empty.alloc.alloc.notify 1 [] (fulfilled x)

def listening (x : Text) : State :=
  {parentFinished x with queue := [(.compare,fulfilled x)]}

def start (p : Phase) (x : Text) : World :=
  ⟨suspended p,(listening x).alloc.put 0 (.pending [.report])⟩

def next (_p : Phase) (x y : Text) := check (string x) (string y)

def compared (p : Phase) (x y : Text) : World :=
  ⟨resume p (suspended p) (string x) (string y),
    (AsyncEdge.pop (start p x)).tasks.notify 0 [.report] (next p x y)⟩

def finished (p : Phase) (x y : Text) : World :=
  ⟨done (compared p x y).data (payload (next p x y)),
    (AsyncEdge.pop (compared p x y)).tasks.notify 2 [] success⟩

def history (p : Phase) (x y : Text) : List Job :=
  [(.compare,fulfilled x),(.report,next p x y)]

theorem launched (p : Phase) (x y : Text) :
    (driver p x y).launch = some (start p x) := by
  cases p <;> rfl

theorem first_job (p : Phase) (x : Text) :
    (start p x).tasks.lookup 1 = some (.settled (fulfilled x)) ∧
    (start p x).tasks.lookup 0 = some (.pending [.report]) ∧
    (start p x).tasks.lookup 2 = some (.pending []) ∧
    (start p x).tasks.queue = [(.compare,fulfilled x)] ∧
    (start p x).data.assertions = [] ∧ (start p x).data.reports = [] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem checked (x y : Text) : (string x).same (string y) = true ↔ x = y := by
  rw [Async.Value.same_iff]
  exact ⟨by intro h;cases h;rfl,by intro h;cases h;rfl⟩

theorem correct (p : Phase) (x : Text) : next p x x = success := by
  unfold next check
  rw [(checked x x).mpr rfl]
  rfl

theorem wrong (p : Phase) {x y : Text} (ne : x ≠ y) : next p x y = failure :=
  ite_eq_right (fun h => ne ((checked x y).mp h))

end JsProof.Test262.AsyncClassSuper

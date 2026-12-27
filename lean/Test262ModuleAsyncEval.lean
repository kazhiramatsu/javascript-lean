import Test262ModuleAsyncQueue
import Test262ModuleAsyncRead

/-!
Resumption passes the delivered reason to the catch environment.
The handler can turn a rejection into normal completion. A suppressed
failed assertion remains in the independent host observation record.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleAsync
open Values

abbrev Answer := Option (Outcome × World)

def proceed (a : Answer) (next : V → World → Answer) : Answer := do
  let (r,s) ← a
  match r with
  | .fulfilled v => next v s
  | .rejected _ => return (r,s)

def asPromise (made : Option (Nat × World)) : Answer := do
  let (id,t) ← made
  return (.fulfilled (.promise id),t)

-- These built-ins are reached only through an unshadowed identifier
-- and a zero-argument construction. No constructed instance escapes.
def inspectMember : String → String → Option Datum
  | "Number","valueOf" | "Array","length" | "Map","size" | "Set","size" =>
    some (.number .posZero)
  | "String","valueOf" => some (.text [])
  | "Boolean","valueOf" => some (.flag false)
  | _,_ => none

def inspect (s : World) (ctor memberName : String) : Answer := do
  let (ref,t) := fresh s (.builtin ctor)
  let (.fulfilled f,u) ← wait t ref | none
  let some (.builtin key) := entity u f | none
  let v ← inspectMember key memberName
  return (.fulfilled (.scalar v),u)

def evaluate (s : World) : Expr → Answer
  | .value i => do return (.fulfilled (← readInput s i),s)
  | .allocate k => do
    guard (captured s k)
    let (v,t) := fresh s k
    return (.fulfilled v,t)
  | .invoke x => do
    let v ← ModuleAwait.lookup x s.env
    let .function d ← entity s v | none
    return (.fulfilled (.scalar d),s)
  | .read x key => do
    let v ← ModuleAwait.lookup x s.env
    let .getter k target effect ← entity s v | none
    guard (k == key)
    return (normal,← edit s target effect)
  | .promise reject input => do
    let v ← readInput s input
    asPromise (if reject then started s (.rejected v) else resolve s v)
  | .construct reject v =>
    asPromise (started s (if reject then .rejected (.scalar v) else .fulfilled (.scalar v)))
  | .chain parent factor =>
    proceed (evaluate s parent) fun v t => do
      let .promise id := v | none
      asPromise (chain t id factor)
  | .wait arg =>
    proceed (evaluate s arg) fun v t => wait t v
  | .discard arg =>
    proceed (evaluate s arg) fun _ t => some (normal,t)
  | .inspect ctor memberName => inspect s ctor memberName

def assign (s : World) (x : String) (arg : Expr) : Answer := do
  -- No action in the right hand side changes the environment chain.
  guard (ModuleAwait.lookup x s.env).isSome
  proceed (evaluate s arg) fun v t => do return (normal,← bind t x v)

def observe (s : World) (equal : Bool) (a b : Expr) : Answer :=
  proceed (evaluate s a) fun x t =>
  proceed (evaluate t b) fun y u =>
    if x.same y == equal then some (normal,checked u true)
    else
      let (err,w) := fresh (checked u false) .error
      some (.rejected err,w)

def leave (x : String) (a : Answer) : Answer := do
  let (out,t) ← a
  let cell :: env := t.env | none
  guard (cell.name == x)
  return (out,{t with env})

def recover (a : Answer) (x : String) (handler : World → Answer) : Answer := do
  let (r,s) ← a
  match r with
  | .fulfilled _ => return (r,s)
  | .rejected reason =>
    let frame : ModuleAwait.Cell := ⟨x,.mutable,some reason⟩
    leave x (handler {s with env := frame :: s.env})

def run : Code → World → Answer
  | .skip,s | .function ..,s | .declare _ none,s => some (normal,s)
  | .seq a b,s => proceed (run a s) fun _ t => run b t
  | .declare x (some arg),s | .assign x arg,s => assign s x arg
  | .expr arg,s => evaluate s arg
  | .edit x effect,s => do return (normal,← edit s x effect)
  | .observe eq a b,s => observe s eq a b
  | .done msg,s => some (normal,report s msg.isSome)
  | .branch cond yes no,s =>
    proceed (evaluate s cond) fun v t => if v.truth then run yes t else run no t
  | .attempt a x handler,s => recover (run a s) x (run handler)

theorem rejection_stops (reason s next) :
    proceed (some (.rejected reason,s)) next = some (.rejected reason,s) := rfl

theorem failed_observation (s : World) (x y : Datum)
    (different : Async.Value.same (.scalar x) (.scalar y) = false) :
    ∃ e t, observe s true (.value (.literal x)) (.value (.literal y)) = some (.rejected e,t) ∧
      t.failures = s.failures+1 := by
  refine ⟨(fresh (checked s false) .error).1,(fresh (checked s false) .error).2,?_,rfl⟩
  change (if Async.Value.same (.scalar x) (.scalar y) == true then some (normal,checked s true)
          else some (.rejected (fresh (checked s false) .error).1,(fresh (checked s false) .error).2))
      = _
  rw [different]
  rfl

theorem done_once (s) : run (.done none) s = some (normal,report s false) := rfl

theorem caught {s handler reason r t x}
    (ran : handler {s with env := ⟨x,.mutable,some reason⟩ :: s.env} =
      some (r,{t with env := ⟨x,.mutable,some reason⟩ :: t.env})) :
    recover (some (.rejected reason,s)) x handler = some (r,t) := by
  change leave x (handler {s with env := ⟨x,.mutable,some reason⟩ :: s.env}) = _
  rw [ran]
  change (guard ((x == x) = true) >>= fun _ => some (r,t)) = some (r,t)
  have same : (x == x) = true := decide_eq_true (Eq.refl x)
  rw [same]
  rfl

end JsProof.Test262.ModuleAsync

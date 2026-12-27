import ObjectKeyedGroups
import ObjectKeyedConstructorLaws

/-!
ECMA-262 2025 §7.3.35. The two key modes share the exact same
iterator and callback loop. A callback receives undefined as its this
argument and two arguments. The key limit precedes every next call.
Input, iterator and callback failures have independent origins.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Keyed
open Values

namespace Groups
open Constructor (Reason)

inductive Origin where
  | normal
  | coercible
  | callable
  | begin
  | overflow
  | next
  | callback
  | key
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Stage where
  | start
  | acquire (cb : ObjectId)
  | pull (it cb : ObjectId)
  | visit (it cb : ObjectId) (v : Value)
  | convert (it cb : ObjectId) (v key : Value)
  | close (it : ObjectId) (stage : Origin) (why : Reason)
  | stop (stage : Origin) (out : Completion Unit)

structure Frame (mode : Mode) where
  stage : Stage
  rows : Rows
  valid : Valid mode rows

structure Request where
  items : Value
  callback : Value

structure Methods (S : Type) where
  effects : Assignment.Closing.Hooks S
  iterator : Value → Heap S → Option (Outcome S ObjectId)
  next : ObjectId → Heap S → Option (Outcome S (Option Value))
  toPropertyKey : Value → Heap S → Option (Outcome S Key)

variable {mode : Mode} {S : Type}

def start (mode : Mode) : Frame mode := ⟨.start,[],True.intro⟩

def Frame.move (f : Frame mode) (stage : Stage) : Frame mode := {f with stage := stage}

def Frame.group (f : Frame mode) (it cb : ObjectId) (v k : Value)
    (ok : Allowed mode k) : Frame mode :=
  ⟨.pull it cb,add k v f.rows,f.valid.added ok v⟩

def pending : Reason → Completion Unit
  | .thrown e => .throwValue e
  | .typeError => .typeError
def maxIndex := 9007199254740991

def select (h : Heap S) (ops : Methods S) (req : Request) : Stage :=
  match req.items with
  | .primitive .undef | .primitive .null => .stop .coercible .typeError
  | _ =>
    match req.callback with
    | .object i =>
      if ops.effects.callable h i then .acquire i else .stop .callable .typeError
    | _ => .stop .callable .typeError

def arrive (cb : ObjectId) : Completion ObjectId → Stage
  | .normal it => .pull it cb
  | .throwValue e => .stop .begin (.throwValue e)
  | .typeError => .stop .begin .typeError

def yieldStep (it cb : ObjectId) : Completion (Option Value) → Stage
  | .normal none => .stop .normal (.normal ())
  | .normal (some v) => .visit it cb v
  | .throwValue e => .stop .next (.throwValue e)
  | .typeError => .stop .next .typeError

def afterCall (it cb : ObjectId) (v : Value) : Completion Value → Stage
  | .normal k => .convert it cb v k
  | .throwValue e => .close it .callback (.thrown e)
  | .typeError => .close it .callback .typeError

def afterKey (f : Frame .property) (it cb : ObjectId) (v : Value) :
    Completion Key → Frame .property
  | .normal k => f.group it cb v (asValue k) (property k)
  | .throwValue e => f.move (.close it .key (.thrown e))
  | .typeError => f.move (.close it .key .typeError)

def process (ops : Methods S) (h : Heap S) (it cb : ObjectId) (v k : Value) :
    (m : Mode) → Frame m → Option (Frame m × Heap S)
  | .collection,f => some (f.group it cb v (canonical k) (collection k),h)
  | .property,f => do
    let (out,t) ← ops.toPropertyKey k h
    return (afterKey f it cb v out,t)

def args (f : Frame mode) (v : Value) : List Value :=
  [v,.primitive (.number (.ofNat (count f.rows)))]

def tick (req : Request) (ops : Methods S) (h : Heap S) (f : Frame mode) :
    Option (Frame mode × Heap S) :=
  match f.stage with
  | .start => some (f.move (select h ops req),h)
  | .acquire cb => do
    let (out,t) ← ops.iterator req.items h
    return (f.move (arrive cb out),t)
  | .pull it cb => do
    if maxIndex ≤ count f.rows then return (f.move (.close it .overflow .typeError),h)
    let (out,t) ← ops.next it h
    return (f.move (yieldStep it cb out),t)
  | .visit it cb v =>
    let (out,t) := ops.effects.call cb .undef (args f v) h
    some (f.move (afterCall it cb v out),t)
  | .convert it cb v k => process ops h it cb v k mode f
  | .close it origin why => do
    let (out,t) ← Assignment.Closing.close ops.effects h it (pending why)
    return (f.move (.stop origin out),t)
  | .stop .. => none

structure End (S : Type) (mode : Mode) where
  phase : Origin
  result : Completion Unit
  heap : Heap S
  rows : Rows
  valid : Valid mode rows

def stopped : Stage → Option (Origin × Completion Unit)
  | .stop origin result => some (origin,result)
  | _ => none

def run (req : Request) (ops : Methods S) :
    Nat → Heap S → Frame mode → Option (End S mode)
  | 0,_,_ => none
  | n+1,h,f =>
    match stopped f.stage with
    | some (origin,result) => some ⟨origin,result,h,f.rows,f.valid⟩
    | none => do
      let (g,t) ← tick req ops h f
      run req ops n t g

end Groups

end JsProof.Objects.Keyed

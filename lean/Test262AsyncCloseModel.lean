
import Test262AsyncCloseRules
import Test262Async

/-! Object layout for the one-iteration Test262 async iterator. The only
   observed properties are own descriptors or a missing return on a pristine
   ordinary object. Preallocated identities never alias. Symbol 0 denotes
   Symbol.asyncIterator. A newly created non-callable symbol uses identity 1. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncClose
open Values
open Objects (Heap Object ObjectId Descriptor)

inductive Reason where
  | saved
  | fresh (name : Text)
  deriving Repr, Lean.ToExpr

inductive Return where
  | object
  | primitive
  | throws (reason : Reason)
  | rejects (reason : Reason)
  | pending
  deriving Repr, Lean.ToExpr

inductive Property where
  | absent | null | undef | symbol | flag
  | getter (write : Bool) (reason : Reason)
  | method (write : Bool) (result : Return)
  deriving Repr, Lean.ToExpr

inductive Body where
  | stop
  | raise (message : Text)
  deriving Repr, Lean.ToExpr

inductive Expect where
  | saved
  | testError
  | typeError
  | ordinary
  | success
  deriving Repr, Lean.ToExpr

structure Program where
  saved : Option Text
  counter : Bool
  property : Property
  body : Body
  expected : Expect
  iterations : Nat
  writes : Option Nat
  deriving Repr, Lean.ToExpr

structure Entry where
  id : ObjectId
  receiver : Objects.Value
  args : List Objects.Value
  deriving Repr, DecidableEq

structure Memory where
  iterations : Nat := 0
  writes : Nat := 0
  calls : List Entry := []
  deriving Repr, DecidableEq

abbrev Store := Heap Memory

def iteratorKey := Objects.Key.symbol 0
def nextKey := Objects.Key.string [110,101,120,116]
def doneKey := Objects.Key.string [100,111,110,101]
def valueKey := Objects.Key.string [118,97,108,117,101]
def nameKey := Objects.Key.string [110,97,109,101]
def messageKey := Objects.Key.string [109,101,115,115,97,103,101]

def Reason.value : Reason → Objects.Value
  | .saved => .object 7
  | .fresh _ => .object 8

def Reason.name : Reason → Text
  | .fresh name => name
  | .saved => []

def Property.label : Property → Text
  | .getter _ e | .method _ (.throws e) | .method _ (.rejects e) => e.name
  | _ => []

def Property.descriptor : Property → Option Descriptor
  | .absent => none
  | .null => some (.fresh (.primitive .null))
  | .undef => some (.fresh .undef)
  | .symbol => some (.fresh (.symbol 1))
  | .flag => some (.fresh (.primitive (.flag true)))
  | .getter .. => some (.accessor (some 5) none true true)
  | .method .. => some (.fresh (.object 6))

def Property.writes : Property → Bool
  | .getter w _ | .method w _ => w
  | _ => false

def Body.exit : Body → Exit
  | .stop => .normal ()
  | .raise _ => .throwValue (.object 9)

private def textField (key : Objects.Key) (v : Text) : Object :=
  { properties := [(key,.fresh (.primitive (.text v)))] }

def iterator (property : Property) : Object :=
  let base : Object := { properties := [(nextKey,.fresh (.object 3))] }
  match property.descriptor with
  | none => base
  | some d => base.put returnKey d

def initial (p : Program) (extra : Memory := {}) : Store :=
  { extra, nodes := [
    { properties := [(iteratorKey,.fresh (.object 2))] }, -- 0 iterable
    iterator p.property,                                  -- 1 iterator
    {}, {},                                                -- 2 iterator method, 3 next
    { properties := [(doneKey,.fresh (.primitive (.flag false))),
                     (valueKey,.fresh (.primitive .null))] }, -- 4 next result
    {}, {},                                                -- 5 getter, 6 return
    textField nameKey (p.saved.getD []),                    -- 7 lexical object
    textField nameKey p.property.label,                     -- 8 fresh thrown object
    textField messageKey (match p.body with | .raise m => m | _ => []), -- 9 Test262Error
    {}, {}, {}, {} ] }                                     -- type error, object, promise, assertion

def callable (id : ObjectId) : Bool := id == 6

def output (p : Property) : ObjectId → ResultValue
  | 2 => .normal (.object 1)
  | 3 => .normal (.object 4)
  | 5 => match p with
    | .getter _ e => .throwValue e.value
    | _ => .typeError
  | 6 => match p with
    | .method _ .object => .normal (.object 11)
    | .method _ .primitive => .normal (.primitive (.flag true))
    | .method _ (.throws e) => .throwValue e.value
    | .method _ (.rejects _) | .method _ .pending => .normal (.object 12)
    | _ => .typeError
  | _ => .typeError

def record (h : Store) (id : Nat) (receiver : Objects.Value) (args : List Objects.Value)
    (write : Bool) : Store :=
  { h with extra := { h.extra with
    calls := h.extra.calls ++ [⟨id,receiver,args⟩]
    writes := if write then h.extra.writes + 1 else h.extra.writes } }

def invoke (p : Property) : Objects.Calls Memory := fun id receiver args h =>
  (output p id,record h id receiver args ((id == 5 || id == 6) && p.writes))

def get (p : Property) (h : Store) (id : Nat) (k : Objects.Key) :=
  Objects.get (invoke p) h id k (.object id) 1

-- Both method calls precede the first await. The returned iterator result
-- is an ordinary object. It is wrapped by PromiseResolve at the boundary.
def firstNext (p : Program) (m : Memory := {}) : Option Store := do
  let (.normal (.object 2),h) ← get p.property (initial p m) 0 iteratorKey | none
  let (.normal (.object 1),h) := invoke p.property 2 (.object 0) [] h | none
  let (.normal (.object 3),h) ← get p.property h 1 nextKey | none
  let (.normal (.object 4),h) := invoke p.property 3 (.object 1) [] h | none
  return h

def iterate (h : Store) : Store :=
  { h with extra := { h.extra with iterations := h.extra.iterations + 1 } }

def afterNext (p : Program) (h : Store) : Option (Step × Store) := do
  let (.normal (.primitive (.flag false)),h) ← get p.property h 4 doneKey | none
  let (.normal (.primitive .null),h) ← get p.property h 4 valueKey | none
  close (invoke p.property) callable (iterate h) 1 p.body.exit 1

def bodyRun (p : Program) (m : Memory) : Option (Step × Store) :=
  firstNext p m >>= afterNext p

-- PromiseResolve of the return method's normal result. The native promise
-- cases either reject or stay pending. The ordinary values cannot be thenable.
def awaited (p : Property) : Objects.Value → Option (Option ResultValue)
  | .object 12 => match p with
    | .method _ .pending => some none
    | .method _ (.rejects e) => some (some (.throwValue e.value))
    | _ => none
  | v => some (some (.normal v))

def asValue : Objects.Value → Option Async.Value
  | .object 9 => some (.testError 9)
  | .object id => some (.object id)
  | .primitive d => some (.scalar d)
  | .symbol _ => none

def Exit.result : Exit → Option Async.Outcome
  | .normal _ => some Async.unitResult
  | .typeError => some (.rejected (.object 10))
  | .throwValue v => (asValue v).map Async.Outcome.rejected

def encode : ResultValue → Option Async.Outcome
  | .normal x => (asValue x).map Async.Outcome.fulfilled
  | .typeError => some (.rejected (.object 10))
  | .throwValue e => (asValue e).map Async.Outcome.rejected

def decode : Async.Outcome → Option ResultValue
  | .fulfilled (.scalar d) => some (.normal (.primitive d))
  | .fulfilled (.object id) => some (.normal (.object id))
  | .rejected (.object id) => some (.throwValue (.object id))
  | _ => none

def conclusion (p : Program) (step : Step) : Option (Option Exit) := do
  match step with
  | .done result => return some result
  | .awaitResult _ value => return step.resume (← awaited p.property value)

def Expect.matches : Expect → Async.Outcome → Bool
  | .success, .fulfilled (.scalar .undef) => true
  | .saved, .rejected (.object 7) => true
  | .ordinary, .rejected (.object 7) | .ordinary, .rejected (.object 8) => true
  | .testError, .rejected (.testError 9) => true
  | .typeError, .rejected (.object 10) => true
  | _, _ => false

end JsProof.Test262.AsyncClose

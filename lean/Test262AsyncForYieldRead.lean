import Test262AsyncForWritePromise
import Test262YieldResume

/-!
A first next call is observed before a second request. A bare yield
belongs to the assignment target. The callback parameters shadow any
outer variables of the same spelling. The two client continuations end
in an actual .then($DONE, $DONE) on the second chain.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncForYield
open Destructuring (Reader)
open Destructuring.Read (take literal)
open Destructuring.Write (Observation)

abbrev Tokens := AsyncForWrite.Tokens
abbrev lexAll := AsyncForWrite.lexAll

inductive Check where
  | value (v : Destructuring.Value)
  | done (v : Destructuring.Value)
  | state (op : Observation)
  deriving Repr, Lean.ToExpr

inductive Request where
  | next (v : Destructuring.Value)
  | returning
  deriving Repr, Lean.ToExpr

inductive Listener where
  | success (checks : List Check)
  | rejects (message : Values.Text) (checks : List Observation) (fault : AsyncGen.Fault)
  deriving Repr, Lean.ToExpr

structure Program where
  loop : Destructuring.Write.Program
  yields : Bool
  first : List Check
  request : Request
  second : Listener
  catches : Bool
  deriving Repr, Lean.ToExpr

def parameter (x : String) : Bool := x == "result" || x == "iterationResult"

def classify (param : Option String) (op : Observation) : Option Check := do
  match op with
  | .basic (.compare true (.read x) key (.const v)) =>
    if parameter x then
      guard (param = some x)
      match key with
      | some (.name "done") => return .done v
      | some (.name "value") => return .value v
      | _ => none
    else return .state op
  | .chain x _ _ (.const _) =>
    guard (!parameter x)
    return .state op
  | _ => none

def parameters : Reader (Option String)
  | ⟨.word x,_⟩ :: ⟨.arrow,false⟩ :: ⟨.lc,_⟩ :: more =>
    if parameter x then some (some x,more) else none
  | ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: ⟨.arrow,false⟩ :: ⟨.lc,_⟩ :: more => some (none,more)
  | _ => none

def success (ts : Tokens) : Option (List Check × Tokens) := do
  let (param,more) ← parameters ts
  let (ops,tail) ← Destructuring.Write.Decode.observations (more.length+1) more
  return (← ops.mapM (classify param),tail)

def second (ts : Tokens) : Option (Listener × Tokens) := do
  if let some (checks,tail) := success ts then
    if let some rest := take [.rc,.rp] tail then
      guard (!checks.isEmpty)
      return (.success checks,rest)
  let (⟨checks,.rejects msg fault⟩,rest) ←
    AsyncForWrite.observer (← take [.lp,.rp] ts) | none
  let _ ← checks.mapM (classify none)
  return (.rejects msg checks fault,rest)

def request (ts : Tokens) : Option (Request × Tokens) := do
  let more ← take [.word "iter",.dot] ts
  if let some rest := take [.word "return",.lp,.rp] more then
    return (.returning,rest)
  let (v,tail) ← literal (← take [.word "next",.lp] more)
  return (.next v,← take [.rp] tail)

def increments : Observation → Bool
  | .basic (.bump _) => true
  | _ => false

def parse (source : Tokens) : Option Program := do
  let (setup,ts) ← AsyncForWrite.setup (source.length+1) source
  let (.generator,head) ← AsyncForWrite.consumer ts | none
  let ((target,_),afterTarget) ← Destructuring.Write.Decode.targetPattern head
  let ts ← take [.word "of"] afterTarget
  let (input,tail) ← AsyncForWrite.single ts
  let ((body,none),ts) ← AsyncForWrite.body (← take [.rp] tail) | none
  guard (body.all increments)
  let ts ← take [.word "let",.word "iter",.eq,.word "fn",.lp,.rp,.semi,.word "iter",
    .dot,.word "next",.lp,.rp,.dot,.word "then",.lp] ts
  let (first,ts) ← success ts
  let (which,ts) ← request ts
  let (listener,ts) ← second (← take [.dot,.word "then",.lp] ts)
  let rest ← take [.dot,.word "then",.lp,.word "$DONE",.comma,.word "$DONE",
    .rp,.semi,.rc] ts
  let catches ← (match rest with
    | [⟨.rp,_⟩,⟨.semi,_⟩] => some false
    | _ => do
      let [] ← take [.comma,.word "$DONE",.rp,.dot,.word "catch",.lp,.word "$DONE",
        .rp,.semi] rest | none
      return true)
  let count := AsyncForWrite.occurrences "yield" source
  guard (count ≤ 1)
  guard (count = AsyncForWrite.occurrences "yield" head - AsyncForWrite.occurrences "yield" afterTarget)
  guard (AsyncForWrite.occurrences "fn" source == 2 && AsyncForWrite.occurrences "iter" source == 3)
  guard (AsyncForWrite.occurrences "eval" source == 0 &&
    AsyncForWrite.occurrences "arguments" source == Destructuring.Write.argumentCaptures setup)
  if count = 0 then
    let .returning := which | none
  let loop : Destructuring.Write.Program :=
    { setup, statement := .forOf, target, argument := .array [input], body }
  return ⟨loop,count == 1,first,which,listener,catches⟩

end JsProof.Test262.AsyncForYield

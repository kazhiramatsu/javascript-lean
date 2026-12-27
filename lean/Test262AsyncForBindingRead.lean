import Test262BindingCorrect
import Test262AsyncGen

/-!
A stateful for-await consumer over a singleton literal array. A delegating
async generator may forward the same input through yield*. The only observer
reads the iteration count on fulfillment or the actual rejection constructor
and optional global counters on rejection. No handler may alter the count.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncForBinding
open Destructuring (Reader)
open Destructuring.Read (take returned nextCode returnCode variableId setupItem
  symbolIterator declarationKind pattern expr block tests finishCall)

abbrev Tokens := Destructuring.Tokens
abbrev lexAll := Destructuring.lexAll

structure Program where
  loop : Destructuring.Program
  form : AsyncGen.Form
  delegated : Bool
  returns : Bool
  observer : AsyncGen.Observer
  after : List Destructuring.Test
  deriving Repr, Lean.ToExpr

-- Method shorthand for next and return does not change the receiver in
-- this grammar. The admitted bodies cannot access this or super.
def shorthand (ts : Tokens) : Option (Destructuring.Setup × Tokens) := do
  let (name,tail) ← variableId ts
  let ts ← take [.eq,.word "function",.lp,.rp,.lc] (← symbolIterator tail)
  let ts ← take [.lc,.word "next",.lp,.rp,.lc] (← returned ts)
  let (next,⟨.rc,_⟩ :: more) ← nextCode ts | none
  let (close,tail) ← match more with
    | ⟨.comma,_⟩ :: tail => do
      let (r,⟨.rc,_⟩ :: rest) ← returnCode (← take [.word "return",.lp,.rp,.lc] tail) | none
      pure (r,rest)
    | _ => some (.absent,more)
  return (.iterator name (.create next close),← take [.rc,.semi,.rc,.semi] tail)

def setup : Nat → Reader (List Destructuring.Setup)
  | 0, _ => none
  | n+1, ts => do
    let some (a,tail) := setupItem ts <|> shorthand ts | return ([],ts)
    if let .arrayMethod _ := a then none
    let (rest,more) ← setup n tail
    return (a :: rest,more)

def singleton (ts : Tokens) : Option (Destructuring.Expr × Tokens) := do
  let (.array [x],tail) ← expr ts | none
  return (.array [x],tail)

def delegation : Reader (Option Destructuring.Expr)
  | ⟨.word "var",_⟩ :: ⟨.word "asyncIter",_⟩ :: ⟨.eq,_⟩ :: ⟨.lp,_⟩ ::
    ⟨.word "async",_⟩ :: ⟨.word "function",false⟩ :: ts => do
    let ⟨.star,false⟩ :: more ← take [.star,.lp,.rp,.lc,.word "yield"] ts | none
    let (input,tail) ← singleton more
    return (some input,← take [.semi,.rc,.rp,.lp,.rp,.semi] tail)
  | ts => some (none,ts)

def consumer : Reader (AsyncGen.Form × String)
  | ⟨.word "async",_⟩ :: ⟨.word "function",false⟩ :: ts => do
    let (gen,tail) ← Destructuring.Read.star ts
    let (name,tail) ← variableId tail
    guard (name == "fn" || name == "gen")
    let form := if gen then AsyncGen.Form.generator else .function
    return ((form,name),← take [.lp,.rp,.lc,.word "for",.word "await",.lp] tail)
  | _ => none

def increments : List Destructuring.Test → Bool
  | [.bump x] => x == "iterCount"
  | _ :: xs => increments xs
  | [] => false

def loopBody : Reader (Bool × List Destructuring.Test)
  | ⟨.lc,_⟩ :: ⟨.word "return",_⟩ :: ⟨.semi,_⟩ :: ⟨.rc,_⟩ :: rest =>
    some ((true,[]),rest)
  | ts => do
    let (checks,tail) ← block ts
    guard (increments checks)
    return ((false,checks),tail)

def call (form : AsyncGen.Form) (name : String) (ts : Tokens) : Option Tokens := do
  let ts ← take [.rc,.word name,.lp,.rp] ts
  let ts ← if form = .generator then take [.dot,.word "next",.lp,.rp] ts else some ts
  take [.dot,.word "then",.lp] ts

def compareGlobal : Destructuring.Test → Bool
  | .compare true (.read _) none (.const (.num _)) => true
  | _ => false

def observer : Reader (AsyncGen.Observer × List Destructuring.Test)
  | ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: ⟨.arrow,false⟩ :: ts => do
    let ⟨.number n,_⟩ :: ts ← take [.word "assert",.dot,.word "sameValue",.lp,
      .word "iterCount",.comma] ts | none
    let ts := match ts with | ⟨.comma,_⟩ :: ⟨.str _,_⟩ :: more => more | _ => ts
    return ((.count n,[]),← take [.rp,.comma,.word "$DONE",.rp] ts)
  | ⟨.word "_",_⟩ :: ⟨.arrow,false⟩ :: ⟨.lc,_⟩ :: ⟨.word "throw",_⟩ ::
    ⟨.word "new",false⟩ :: ⟨.word "Test262Error",_⟩ :: ⟨.lp,_⟩ :: ⟨.str _,_⟩ :: ts => do
    let ⟨.arrow,false⟩ :: ts ← take [.rp,.semi,.rc,.comma,.lp,.lc,.word "constructor",.rc,.rp] ts
      | none
    let ⟨.word kind,_⟩ :: ts ← take [.lc,.word "assert",.dot,.word "sameValue",.lp,
      .word "constructor",.comma] ts | none
    let fault ← match kind with
      | "Test262Error" => some AsyncGen.Fault.testError
      | "TypeError" => some .typeError
      | "ReferenceError" => some .referenceError
      | _ => none
    let ts ← finishCall ts
    let (after,tail) ← tests (ts.length+1) ts
    guard (after.all compareGlobal)
    return ((.rejects fault,after),← take [.rc,.rp] tail)
  | _ => none

def parse (ts : Tokens) : Option Program := do
  let (initial,ts) ← setup (ts.length+1) ts
  let (via,ts) ← delegation ts
  let ((form,name),ts) ← consumer ts
  let (lexical,ts) ← declarationKind ts
  let ((target,names),⟨.word "of",_⟩ :: tail) ← pattern ts | none
  guard (!names.contains "iterCount")
  let (input,ts) ← match via with
    | none => singleton tail
    | some value => do
      guard (!names.contains "asyncIter")
      pure (value,← take [.word "asyncIter"] tail)
  let ((returns,body),ts) ← loopBody (← take [.rp] ts)
  let ((obs,after),tail) ← observer (← call form name ts)
  let [] ← take [.dot,.word "then",.lp,.word "$DONE",.comma,.word "$DONE",.rp,.semi] tail | none
  let reserved := if via.isSome then [name,"asyncIter"] else [name]
  let loop : Destructuring.Program := {
    setup := initial, site := .forOf lexical, pattern := target, names,
    argument := input, body, resume := false, expected := none, after := [], reserved }
  return ⟨loop,form,via.isSome,returns,obs,after⟩

end JsProof.Test262.AsyncForBinding

import Test262WriteCorrect
import Test262AsyncForBinding

/-!
A Script declares mutable lexical slots before calling a single async
function, or requesting the first result of an async generator. Assignment
targets are references in this environment. No loop-head bindings are
created. The observer reads retained values before checking the final
counter or the actual constructor of the rejection.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncForWrite
open Destructuring (Reader)
open Destructuring.Read (take fnBody finishCall variableId setupItem)
open Destructuring.Write (Preparation Observation Modes)

abbrev Tokens := Destructuring.Write.Tokens
abbrev lexAll := Destructuring.Write.lexAll

inductive Listener where
  | count (expected : Nat)
  | countOnly (expected : Nat)
  | rejection (message : Values.Text)
  | rejects (message : Values.Text) (expected : AsyncGen.Fault)
  deriving Repr, Lean.ToExpr

structure Observer where
  checks : List Observation
  listener : Listener
  deriving Repr, Lean.ToExpr

structure Names where
  source : String
  keys : List String
  deriving Repr, Lean.ToExpr

structure Program where
  loop : Destructuring.Write.Program
  form : AsyncGen.Form
  observer : Observer
  names : Option Names
  argumentsSlot : Bool
  sloppyOnly : Bool
  helper : Bool
  deriving Repr, Lean.ToExpr

def asLet (ts : Tokens) : Option (Preparation × Tokens) := do
  let (x,tail) ← Destructuring.Write.Decode.targetId ts
  let some more := take [.eq] tail | return (.mutableLocal x (.atom (.const .undef)),tail)
  if let some rest := take [.word "function",.star] more then
    let (fn,rest) ← fnBody true rest
    return (.action (.routine x fn),rest)
  let (v,rest) ← Destructuring.Write.Decode.value more
  return (.mutableLocal x v,rest)

def declarations : Nat → Reader (List Preparation)
  | 0,_ => none
  | n+1,ts => do
    let (op,more) ← asLet ts
    if let some rest := take [.comma] more then
      let (ops,tail) ← declarations n rest
      return (op :: ops,tail)
    return ([op],← Runtime.Parse.endStmt more)

-- Method code in a literal cannot run during property installation.
-- The lexical binding is initialized before any use of its value.
def iterable (ts : Tokens) : Option (List Preparation × Tokens) := do
  let (x,ts) ← variableId ts
  let ts ← Destructuring.Read.symbolIterator (← take [.eq,.lc] ts)
  let ts ← take [.lp,.rp,.lc] ts
  let (method,rest) ← (do
    if let some (e,tail) := Destructuring.Read.throwStatement ts then
      return (Destructuring.IteratorMethod.raise e,tail)
    let (target,tail) ← variableId (← Destructuring.Read.returned ts)
    return (.forward target,← take [.semi] tail))
  let tail ← take [.rc,.rc,.semi] rest
  return ([.mutableLocal x (.object []), .action (.iterator x method)],tail)

def prepare : Reader (List Preparation)
  | ⟨.word "let",_⟩ :: ts => do
    if let some (fn,tail) := Destructuring.Write.Decode.boundGenerator ts then
      return ([fn],tail)
    if let some ([.reserve x,.iterator y next code],tail) :=
        Destructuring.Write.Decode.iteratorObject ts then
      guard (x = y)
      return ([.mutableLocal x (.atom (.const .undef)), .iterator y next code],tail)
    iterable ts <|> declarations (ts.length+1) ts
  | ⟨.word "const",_⟩ :: ts => do
    let (x,⟨.eq,_⟩ :: more) ← variableId ts | none
    let (v,⟨.semi,_⟩ :: tail) ← Destructuring.Write.Decode.value more | none
    return ([.action (.declare x true v)],tail)
  | ts => do
    if let some (p,more) := Destructuring.Write.Decode.forwarded ts <|>
        Destructuring.Write.Decode.fixed ts <|> Destructuring.Write.Decode.prepareAssignment ts then
      return ([p],more)
    let (item,tail) ← setupItem ts <|> AsyncForBinding.shorthand ts
    match item with
    | .iterator .. | .hidden .. => return ([.action item],tail)
    | _ => none

def setup : Nat → Reader (List Preparation)
  | 0,_ => none
  | _+1,⟨.word "let",_⟩ :: ⟨.word "iterCount",_⟩ :: ⟨.eq,_⟩ :: ⟨.number 0,_⟩ ::
      ⟨.semi,_⟩ :: tail => some ([.mutableLocal "iterCount" (.atom (.const (.num 0)))],tail)
  | n+1,ts => do
    let (first,more) ← prepare ts
    let (others,tail) ← setup n more
    return (first ++ others,tail)

def consumer : Reader AsyncGen.Form
  | ⟨.word "async",_⟩ :: ⟨.word "function",false⟩ :: ts => do
    let (gen,tail) ← Destructuring.Read.star ts
    return (if gen then .generator else .function,
      ← take [.word "fn",.lp,.rp,.lc,.word "for",.word "await",.lp] tail)
  | _ => none

def keyChecks : Nat → Nat → Reader (List String)
  | 0,_,_ => none
  | n+1,i,ts => do
    let some rest := take [.word "assert",.dot,.word "sameValue",.lp,.word "keys",.lb] ts
      | return ([],ts)
    let ⟨.number j,_⟩ :: ⟨.rb,_⟩ :: ⟨.comma,_⟩ :: ⟨.str units,_⟩ :: tail := rest | none
    guard (i = j)
    let x ← Destructuring.Read.stringName units
    let (more,last) ← keyChecks n (i+1) (← finishCall tail)
    return (x :: more,last)

def objectNames (ts : Tokens) : Option (Names × Tokens) := do
  let ts ← take [.word "let",.word "keys",.eq,.word "Object",.dot,
    .word "getOwnPropertyNames",.lp] ts
  let (obj,tail) ← variableId ts
  let ⟨.number k,_⟩ :: rest ← take [.rp,.semi,.word "assert",.dot,.word "sameValue",.lp,
    .word "keys",.dot,.word "length",.comma] tail | none
  let (keys,rest) ← keyChecks (rest.length+1) 0 (← finishCall rest)
  guard (keys.length = k)
  return (⟨obj,keys⟩,rest)

def body (ts : Tokens) : Option ((List Observation × Option Names) × Tokens) := do
  let ts ← take [.lc] ts
  let (ops,tail) ← Destructuring.Write.Decode.observations (ts.length+1) ts
  -- The synchronous reader can reserve a var for its ownNames command.
  -- In a function that would create a different, hoisted local binding.
  guard (ops.all fun | .ownNames .. | .keysLength .. => false | _ => true)
  if let some (names,tail) := objectNames tail then
    let (.bump "iterCount",tail) ← Destructuring.Read.statement tail | none
    return ((ops,some names),← take [.rc,.rc] tail)
  let .basic (.bump "iterCount") :: before := ops.reverse | none
  return ((before.reverse,none),← take [.rc,.rc] tail)

-- The holder name is reserved across the entire Script. The declaration
-- of promise occurs at the call site, after evaluation of the argument.
def start (form : AsyncGen.Form) (ts : Tokens) : Option (String × Tokens) := do
  let ⟨.word name,_⟩ :: ts ← take [.word "let"] ts | none
  guard (name == "promise" || (name == "iter" && form == .generator))
  let ts ← take [.eq,.word "fn",.lp,.rp] ts
  let ts ← if name == "iter" then
      take [.semi,.word name,.dot,.word "next",.lp,.rp] ts
    else do
      let ts ← if form == .generator then take [.dot,.word "next",.lp,.rp] ts else some ts
      take [.semi,.word name] ts
  return (name,← take [.dot,.word "then",.lp,.lp,.rp] ts)

def extra : Observation → Bool
  | .basic (.compare true (.read x) none (.const _)) => x != "constructor"
  | _ => false

def count : Reader Observer
  | ⟨.lc,_⟩ :: ts => do
    let (checks,tail) ← Destructuring.Write.Decode.observations (ts.length+1) ts
    let .basic (.compare true (.read "iterCount") none (.const (.num n))) :: others :=
      checks.reverse | none
    guard (others.all extra)
    if let some rest := take [.rc,.rp] tail then return (⟨others.reverse,.countOnly n⟩,rest)
    return (⟨others.reverse,.count n⟩,← take [.rc,.comma,.word "$DONE",.rp] tail)
  | ts => do
    let ⟨.number n,_⟩ :: ts ← take [.word "assert",.dot,.word "sameValue",.lp,
      .word "iterCount",.comma] ts | none
    let ts := match ts with | ⟨.comma,_⟩ :: ⟨.str _,_⟩ :: more => more | _ => ts
    return (⟨[],.count n⟩,← take [.rp,.comma,.word "$DONE",.rp] ts)

def observer (ts : Tokens) : Option (Observer × Tokens) := do
  let ⟨.arrow,false⟩ :: ts := ts | none
  if let some pair := count ts then return pair
  let ⟨.str message,_⟩ :: ts ← take [.word "$DONE",.lp] ts | none
  let ⟨.arrow,false⟩ :: ⟨.lc,_⟩ :: ts ← take [.rp,.comma,.lp,.lc,.word "constructor",.rc,.rp] ts
    | none
  let (checks,ts) ← Destructuring.Write.Decode.observations (ts.length+1) ts
  guard (checks.all extra)
  if let some rest := take [.rc,.rp] ts then
    guard (!checks.isEmpty)
    return (⟨checks,.rejection message⟩,rest)
  let ⟨.word name,_⟩ :: ts ← take [.word "assert",.dot,.word "sameValue",.lp,.word "constructor",
    .comma] ts | none
  let fault ← match name with
    | "Test262Error" => some AsyncGen.Fault.testError
    | "TypeError" => some .typeError
    | "ReferenceError" => some .referenceError
    | _ => none
  return (⟨checks,.rejects message fault⟩,← take [.rc,.rp] (← finishCall ts))

def occurrences (x : String) (ts : Tokens) : Nat :=
  (ts.filter (fun t => t.lexeme == .word x)).length

def lexical (x : String) : Preparation → Bool
  | .mutableLocal name _ => name == x
  | _ => false

def argumentRead : Observation → Bool
  | .basic (.compare true (.read "arguments") none (.const _)) => true
  | _ => false

def simpleSlot : Preparation → Bool
  | .mutableLocal _ (.atom (.const _)) => true
  | _ => false

def single (ts : Tokens) : Option (Destructuring.Expr × Tokens) := do
  if let some (.array [v],tail) := Destructuring.Write.Decode.value ts then return (v,tail)
  let (.freshSymbol,tail) ← Destructuring.Write.Decode.value (← take [.lb] ts) | none
  return (.freshSymbol,← take [.rb] tail)

def core (source : Tokens) : Option Program := do
  let (ops,ts) ← setup (source.length+1) source
  let (form,ts) ← consumer ts
  let ((target,bound),⟨.word "of",_⟩ :: ts) ← Destructuring.Write.Decode.targetPattern ts | none
  let (v,⟨.rp,_⟩ :: ts) ← single ts | none
  let ((checks,names),ts) ← body ts
  let (holder,ts) ← start form ts
  let (listener,ts) ← observer ts
  let [] ← take [.dot,.word "then",.lp,.word "$DONE",.comma,.word "$DONE",.rp,.semi] ts | none
  guard (occurrences "fn" source == 2 && occurrences holder source == 2)
  if let some plan := names then
    -- The temporary block-local keys array must be invisible to all
    -- expressions and checks except its own designated sequence.
    guard (occurrences "keys" source == plan.keys.length+2)
  let argumentsSlot := occurrences "arguments" source != Destructuring.Write.argumentCaptures ops
  if argumentsSlot then
    -- Only direct targets and comparisons can see the function slot.
    -- A surrounding let of the same name is restored at scope exit.
    guard (ops.all simpleSlot && bound.contains "arguments")
    guard (occurrences "arguments" source == bound.count "arguments" +
      (checks.filter argumentRead).length + (ops.filter (lexical "arguments")).length)
  let usesEval := occurrences "eval" source != 0
  let namesYield := occurrences "yield" source != Destructuring.Write.generatorYields ops
  guard (!usesEval || ops.any (lexical "eval"))
  guard (!namesYield || (form == .function && ops.any (lexical "yield")))
  let loop : Destructuring.Write.Program := {
    setup := ops, statement := .forOf, target,
    argument := .array [v], body := checks }
  return ⟨loop,form,listener,names,argumentsSlot,argumentsSlot || usesEval || namesYield,occurrences "verifyProperty" source != 0⟩

def parse : Tokens → Option Program
  | ⟨.lc,_⟩ :: ts => do
    let (inside,[]) ← Destructuring.Write.Decode.splitBlock 0 ts | none
    core inside
  | ts => core ts

end JsProof.Test262.AsyncForWrite

import Test262AsyncPromiseReactionSyntax

/-!
Function bodies have ordinary formals and no local this-mode directive. The reader admits exact diagnostic suffixes and return boundaries. Every source setup has unique bindings, one known origin and optional multiple sibling chains.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseReaction
open PromiseMethod (take message sameLine)
open Async (Outcome)
open Values (Text)

abbrev Tokens := Runtime.Tokens
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)
def lexAll := PromiseMethod.lexAll

structure Scope where
  obj : Bool := false
  expected : Bool := false
  log : Bool := false
  counters : Bool := false
  getter : Bool := false
  sequence : Bool := false
  param : Option String := none

def counter (s : Scope) (x : String) : Option Counter :=
  if x == "callCount" && s.getter then some .constructorReads
  else if x == "fulfilledCallCount" && s.counters then some .fulfilled
  else if x == "rejectedCallCount" && s.counters then some .rejected
  else none

def text : Reader Text
  | ⟨.str value,_⟩ :: more => some (value,more)
  | _ => none

def term (s : Scope) : Reader Term
  | ⟨.number n,_⟩ :: ts => some (.literal (.number (Values.Number.ofNat n)),ts)
  | ⟨.str str,_⟩ :: ts => some (.literal (.text str),ts)
  | ⟨.word "undefined",_⟩ :: ts => some (.literal .undef,ts)
  | ⟨.word "this",_⟩ :: ts => some (.receiver,ts)
  | ⟨.word "arguments",_⟩ :: ⟨.dot,_⟩ :: ⟨.word "length",_⟩ :: ts => some (.arity,ts)
  | ⟨.word "sequence",_⟩ :: ⟨.dot,_⟩ :: ⟨.word "length",_⟩ :: ts => do
    guard s.sequence
    return (.length,ts)
  | ⟨.word x,_⟩ :: ts => do
    if s.param == some x then return (.argument,ts)
    if x == "obj" && s.obj then return (.obj,ts)
    if x == "log" && s.log then return (.text,ts)
    if x == "expectedThis" && s.expected then return (.expected,ts)
    return (.counter (← counter s x),ts)
  | _ => none

def errorText (s : Scope) : Reader Diagnostic := fun ts => do
  let (a,rest) ← text ts
  guard (!a.isEmpty)
  let (str,tail) := match rest with
    | ⟨.plus,_⟩ :: ⟨.str b,_⟩ :: more => (a ++ b,more)
    | _ => (a,rest)
  if let some more := take [.plus] tail then
    let (x,last) ← term s more
    return (⟨str,some x⟩,last)
  return (⟨str,none⟩,tail)

def seqEffect (s : Scope) : Reader Effect
  | ⟨.word "sequence",_⟩ :: ⟨.dot,_⟩ :: ⟨.word "push",_⟩ :: ⟨.lp,_⟩ :: ts => do
    guard s.sequence
    let (x,tail) ← term s ts
    let valid : Bool := match x with | .literal (.number _) | .argument => true | _ => false
    guard valid
    return (.push x,← take [.rp,.semi] tail)
  | ⟨.word "assert",_⟩ :: ⟨.dot,_⟩ :: ⟨.word "sameValue",_⟩ :: ⟨.lp,_⟩ :: ts => do
    guard s.sequence
    let tail ← take [.word "sequence",.dot,.word "length",.comma] ts
    let ⟨.number n,_⟩ :: rest := tail | none
    return (.assertion (.same .length (.literal (.number (Values.Number.ofNat n)))),← message rest)
  | ⟨.word "checkSequence",_⟩ :: ⟨.lp,_⟩ :: ⟨.word "sequence",_⟩ :: ts => do
    guard s.sequence
    return (.assertion .consecutive,← message ts)
  | _ => none

def readEffect (s : Scope) : Reader Effect
  | ⟨.word "if",_⟩ :: ⟨.lp,_⟩ :: ts => do
    let (a,ts) ← term s ts
    let (b,ts) ← term s (← take [.word "!=="] ts)
    let (msg,ts) ← errorText s (← take [.rp,.lc,.word "$DONE",.lp] ts)
    return (.guardTest (.strict a b) msg,← take [.rp,.semi,.word "return",.semi,.rc] ts)
  | ⟨.word "$DONE",_⟩ :: ⟨.lp,_⟩ :: ts => do
    if let some rest := take [.rp,.semi] ts then return (.report (.literal .undef),rest)
    let (msg,tail) ← text ts
    guard (!msg.isEmpty)
    return (.report (.literal (.text msg)),← take [.rp,.semi] tail)
  | ⟨.word "log",_⟩ :: ⟨.addEq,_⟩ :: ⟨.str val,_⟩ :: ⟨.semi,_⟩ :: ts => do
    guard s.log
    return (.append val,ts)
  | ⟨.word name,_⟩ :: ⟨.addEq,_⟩ :: ⟨.number 1,_⟩ :: ⟨.semi,_⟩ :: ts => do
    let c ← counter s name
    guard (decide (c ≠ .constructorReads))
    return (.inc c,ts)
  | ⟨.word "throw",_⟩ :: ⟨.word "new",false⟩ :: ⟨.word name,_⟩ :: ⟨.lp,_⟩ :: ts => do
    guard (name == "Error" || name == "Test262Error")
    let tail := match ts with | ⟨.str _,_⟩ :: rest => rest | _ => ts
    return (.raise (name == "Test262Error"),← take [.rp,.semi] tail)
  | ts => seqEffect s ts

def handler (s : Scope) : Reader Handler
  | ⟨.word "$DONE",_⟩ :: ts => some (.done,ts)
  | ⟨.word "function",_⟩ :: ⟨.lp,_⟩ :: ts => do
    let (params,ts) ← PromiseMethod.formals ts
    guard (params == [] || params == ["arg"] || params == ["msg"])
    let frame := {s with param := params.head?}
    let (effects,rest) ← PromiseMethod.block (readEffect frame) 13 (← take [.lc] ts)
    return (.callback effects,rest)
  | _ => none

def link (s : Scope) : Reader Link
  | ⟨.dot,_⟩ :: ⟨.word "then",_⟩ :: ⟨.lp,_⟩ :: ts => do
    if let some rest := take [.rp] ts then return (⟨.absent,.absent⟩,rest)
    let (yes,tail) ← handler s ts
    if let some more := take [.comma] tail then
      let (no,rest) ← handler s more
      return (⟨yes,no⟩,← take [.rp] rest)
    return (⟨yes,.absent⟩,← take [.rp] tail)
  | ⟨.dot,_⟩ :: ⟨.word "catch",_⟩ :: ⟨.lp,_⟩ :: ts => do
    let (no,tail) ← handler s ts
    return (⟨.absent,no⟩,← take [.rp] tail)
  | _ => none

def links (s : Scope) : Nat → Reader (List Link)
  | 0,_ => none
  | _+1,⟨.semi,_⟩ :: ts => some ([],ts)
  | n+1,ts => do
    let (first,tail) ← link s ts
    let (more,rest) ← links s n tail
    return (first :: more,rest)

def observations (s : Scope) (name : String) : Nat → Tokens → Option (List Top)
  | 0,_ => none
  | _+1,[] => some []
  | n+1,ts => do
    let (actions,tail) ← links s 6 (← take [.word name] ts)
    guard (!actions.isEmpty)
    return .action (.chain 0 actions) :: (← observations s name n tail)

def expected : Reader (Option Bool) := fun ts => do
  let some tail := take [.word "expectedThis",.eq] ts | return (none,ts)
  if let some rest := take [.word "this",.comma] tail then return (some false,rest)
  return (some true,← take [.word "undefined",.comma] tail)

def callOnObject (ts : Tokens) : Option Program := do
  let (want,ts) ← expected (← take [.word "var"] ts)
  let ⟨.word op,_⟩ :: tail ← take [.word "obj",.eq,.lc,.rc,.semi,.word "var",.word "p",.eq,
    .word "Promise",.dot] ts | none
  guard (op == "resolve" || op == "reject")
  let scope : Scope := {obj := true,expected := want.isSome}
  let (actions,[]) ← links scope 6 (← take [.lp,.word "obj",.rp] tail) | none
  guard (!actions.isEmpty)
  return ⟨[some (Async.outcome (op == "reject") objectValue)],
    [.action (.chain 0 actions)],false,false,want⟩

def create (name : String) : Reader Outcome := fun ts => do
  let tail ← take [.word "var",.word name,.eq,.word "new",.word "Promise",.lp] ts
  let ([.invoke reject (.literal .undef)],tail) ← PromiseMethod.executor {} tail | none
  return (Async.outcome reject Async.undef,← take [.rp,.semi] tail)

def getterTest (ts : Tokens) : Option Program := do
  let (input,tail) ← create "prms" (← take [.word "var",.word "callCount",.eq,.number 0,.semi] ts)
  let rest ← take [.word "Object",.dot,.word "defineProperty",.lp,.word "prms",.comma,
    .str ((bytes "constructor").map Char.toNat),.comma,.lc,.word "get",.colon,
    .word "function",.lp,.rp,.lc,.word "callCount",.addEq,.number 1,.semi,.word "return"] tail
  guard (sameLine rest)
  let tail ← take [.word "Promise",.semi,.rc,.rc,.rp,.semi] rest
  let code ← observations {getter := true} "prms" 10 tail
  return ⟨[some input],code,false,true,none⟩

def siblings (ts : Tokens) : Option Program := do
  let (input,tail) ← create "promise" ts
  let (scope,rest) ← if let some more := take [.word "var",.word "log",.eq,.str [],.semi] tail then
      pure (({log := true} : Scope),more)
    else do
      let more ← take [.word "var",.word "fulfilledCallCount",.eq,.number 0,.semi,.word "var",
        .word "rejectedCallCount",.eq,.number 0,.semi] tail
      pure (({counters := true} : Scope),more)
  return ⟨[some input],← observations scope "promise" 10 rest,false,false,none⟩

end JsProof.Test262.AsyncPromiseReaction
